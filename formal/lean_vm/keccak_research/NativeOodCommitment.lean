import NativeOodTransfer

namespace AnnexC.FreshOod
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.CommitmentSelection
open AnnexC.RootSoundness AnnexC.NativeReachableBatch
open scoped ENNReal

/-- All OOD coordinates use the actual pinned duplex over the lazy permutation.
For every bounded-width strategy after the committed word, charge successful
completion without a nearby stack satisfying the returned openings and
replaying every completed padded Keccak digest correctly. Subsequent
verifier instructions still use the interactive experiment. -/
theorem committed_nonce (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (S : Strategy) (h : List Ev) (shape : ShapeOK₀ (verifierLayout prog s).stackLog rate (commits h))
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S h)
    (sp : Sponge) (nonce : E) (log : Edges) (H : Nat) (room : H < population KeccakState) :
    let layout := verifierLayout prog s
    let μ := layout.stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0)
    let bad := fun (r : StackObservation) (_ : List Ev) => indE
      (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
    mean ((attempt sp nonce n).run log) (fun p => Rom.ind (powOk Whir.oodGrindingBits p.1.1 = true) *
      afterPoint layout rate computedBytecodeValue (publicInputDigest input) S h p.1.2 bad) ≤
      entryException sp nonce n H log +
        (correction KeccakState H ^ (n+1) * (7648888 / (2:ℝ≥0∞)^143) +
        (n:ℝ≥0∞) * repeatCharge H) := by
  dsimp only
  let layout := verifierLayout prog s
  let d := publicInputDigest input
  let P := s.τ 5 - 4
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  have ht : s.τ 5 = P+4 := (Nat.sub_add_cancel (by omega)).symm
  have degree : 2*(P+4)+75 ≤ Fintype.card E := by rw [←ht,card_E]; omega
  have staged : FixedBound prog s P rate d (1503/(2:ℝ≥0∞)^128) := by
    intro q ood bus hf st hist
    exact (StackSurvival.stages prog s q P ht degree rate ood bus hf d st hist).trans
      (StackSurvival.charge_cap P (ht ▸ hi))
  have lok : LeanVM.Protocol.EndToEnd.Front.LayoutOk s := ⟨ha.1,ha.2.1,ha.2.2.1⟩
  have built : buildLayout (bytecodeWords prog) s.logMem (tableRows s) = some layout := by
    simp only [buildLayout_eq,lok,↓reduceIte]; rfl
  have cond := OccupancyCommitment.integrated_occupancy _ opening prog s P ht
    (Claims.buildLayout_ok built) rate adm input S h shape words _ staged
  dsimp only at cond
  have budget := cond.trans (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (CommittedSoundness.separation adm)) zero_le) le_rfl)
  have rounded : (1 + errE 240030) * (1503 / (2:ℝ≥0∞)^128) +
      (errE 17272 + 953764*((2:ℝ≥0∞)⁻¹)^125) ≤ 7648888/(2:ℝ≥0∞)^128 := by
    rw [AnnouncedSoundness.err_scale,AnnouncedSoundness.err_scale]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_div,
      ENNReal.toReal_pow,ENNReal.toReal_inv]
    norm_num
  have result := native_ood_transfer layout rate n height computedBytecodeValue d S h _
    (fun _ _ => indE_le_one _) _ (budget.trans rounded) sp nonce log H room
  have grind : (2:ℝ≥0∞)⁻¹ ^ Whir.oodGrindingBits * (7648888/2^128) =
      7648888/2^143 := by
    rw [show Whir.oodGrindingBits = 15 from rfl,div_eq_mul_inv,div_eq_mul_inv,ENNReal.inv_pow,
      ENNReal.inv_pow,show (143:Nat)=15+128 from rfl,pow_add]
    ac_rfl
  simpa only [grind] using result

end AnnexC.FreshOod
