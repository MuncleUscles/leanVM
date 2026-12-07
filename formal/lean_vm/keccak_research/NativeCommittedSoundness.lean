import NativeStackSurvival
import ExtractedCommitments

/-! Annex C and its actual commitment opening at d3228718.
An accepting signed execution is charged whenever *no* one nearby stack
satisfies all the returned claims and all its padded replay paths. -/
namespace AnnexC.CommittedSoundness

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.RootSoundness
open scoped ENNReal

/-- All 60 Johnson list bounds are calculated by the original integer functions
on the generated fold table. The height-30, rate-1 row attains 127. -/
theorem list_limit {μ rate : Nat} (adm : Whir.Admissible μ rate) :
    Whir.Params.listMax₀ μ rate ≤ 127 := by
  have table : ∀ μ < Whir.maxLogStack+1, ∀ rate < 5, Whir.Admissible μ rate →
      Whir.Params.listMax₀ μ rate ≤ 127 := by decide +kernel
  exact table μ (Nat.lt_succ_of_le adm.2.1) rate (Nat.lt_succ_of_le adm.2.2.2) adm

theorem attained_list : Whir.Params.listMax₀ 30 1 = 127 := by decide +kernel

theorem separation {μ rate : Nat} (adm : Whir.Admissible μ rate) :
    oodError (Whir.Params.listMax₀ μ rate) μ ≤ errE 240030 := by
  have count := Nat.mul_le_mul (Nat.choose_le_choose 2 (list_limit adm)) adm.2.1
  have limit : Nat.choose 127 2 * Whir.maxLogStack = 240030 := by
    rw [Nat.choose_two_right]
    decide
  rw [limit] at count
  change ((_ : Nat) : ℝ≥0∞) / Fintype.card E ≤ _
  rw [div_eq_mul_inv, errE]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) zero_le

theorem batching {μ rate n : Nat} (adm : Whir.Admissible μ rate) (width : n ≤ maxStackedClaims) :
    eBatch n (Whir.Params.listMax₀ μ rate) ≤ errE 64897 := by
  have small : n-1 ≤ 511 := Nat.sub_le_sub_right width 1
  have count : (n-1)*Whir.Params.listMax₀ μ rate ≤ 64897 := Nat.mul_le_mul small (list_limit adm)
  unfold eBatch errE
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) zero_le

private theorem component_sum :
    errE 240030 + (1503 / (2 : ℝ≥0∞)^128) + (errE 64897 + 953764*((2 : ℝ≥0∞)⁻¹)^125) =
      7936542 / (2 : ℝ≥0∞)^128 := by
  rw [AnnouncedSoundness.err_scale, AnnouncedSoundness.err_scale, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.inv_pow, show ((2 : ℝ≥0∞)⁻¹)^125 = (2 : ℝ≥0∞)^3 * ((2 : ℝ≥0∞)⁻¹)^128 from
      (AnnouncedSoundness.scale 3 125).symm]
  ring

/-- Arbitrary adaptive signed scalar and commitment replies. Successful paths
with no suitable committed stack include both an incorrect padded replay and
failure of the real WHIR opening to supply any witness. -/
theorem signed_all (prog : LeanIsaProgram) (input : PublicInput) (r : ExtractedCommitments.Replies) :
    let code := bytecodeWords prog
    let d := publicInputDigest input
    SignedVerifier.rawExpect (ExtractedCommitments.prover (verifyExecution computedBytecodeValue code d) r)
      (fun z t => indE (¬AnnouncedSoundness.good prog z t)) (observed code d) [] ≤
        7936542 / (2 : ℝ≥0∞)^128 := by
  dsimp only
  let d := publicInputDigest input
  let W := ExtractedCommitments.prover (verifyExecution computedBytecodeValue (bytecodeWords prog) d) r
  apply AnnouncedSoundness.signed_all_of_root _ prog input W (fun l lr _ ret => ExtractedCommitments.valid _ _ _ l lr ret)
  intro s ha rate adm h empty words
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  let P := s.τ 5 - 4
  have ht : s.τ 5 = P+4 := (Nat.sub_add_cancel (by omega)).symm
  have degree : 2*(P+4)+75 ≤ Fintype.card E := by rw [←ht, card_E]; omega
  have staged : CommitmentSelection.FixedBound prog s P rate d (1503/(2:ℝ≥0∞)^128) := by
    intro q ood bus hf S hist
    exact (StackSurvival.stages prog s q P ht degree rate ood bus hf d S hist).trans (StackSurvival.charge_cap P (ht ▸ hi))
  have certified : OpeningBound (errE 64897 + 953764*((2 : ℝ≥0∞)⁻¹)^125) :=
    WhirSchedule.certified_with_batch _ (fun admissible width => batching admissible width)
  refine (from_root_of_stages _ certified prog s P ht rate adm input W.decoded h empty words _ staged).trans ?_
  exact (add_le_add (add_le_add (separation adm) le_rfl) le_rfl).trans component_sum.le

end AnnexC.CommittedSoundness
