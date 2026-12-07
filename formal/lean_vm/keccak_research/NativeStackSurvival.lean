import NativeAdaptiveSurvival
import CommitmentSelection

/-! Follow the sharper Annex C degree schedule through the real ring switch and
the opening of the committed stack. The Keccak prover can report arbitrary
terminal column and slice values. -/
namespace AnnexC.StackSurvival

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening
open scoped ENNReal

theorem stages (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (ht : s.τ 5 = P+4) (hlayer : 2*(P+4)+75 ≤ Fintype.card E)
    (rate : Nat) (ood : Verifier.StackClaim) (bus : BusResult) (hf : opKeccak < bus.forms.length)
    (input : Digest256) (S : Strategy) (h : List Ev) :
    expect S (RingOpening.stages (verifierLayout prog s) rate ood bus input) h (fun z _ => indE
      (allHold q z.2 ∧ ¬ PublicStatement.holds (P+4) (qkOf (verifierLayout prog s) q) z.1.1 z.1.2)) ≤
      ExactZero.loss (P+4) + errE (24*(P+4)+928) := by
  apply stages_bound_of prog s q P ht rate ood bus hf input S h
  intro pt out len width prior fresh bad
  let col := qkOf (verifierLayout prog s) q
  have opening := LayerSurvival.verifier P col pt out len width hlayer S fresh bad
  have cost : expect S (verifyKeccak (P+4) pt out) fresh (fun r _ => indE (openings (P+4) col r)) ≤
      errE (24*(P+4)+926) := by
    exact (by simpa only [true_implies] using opening : _ ≤ _).trans (AdaptiveSurvival.verifier_rate_le P hlayer)
  rw [show 24*(P+4)+928 = (24*(P+4)+926)+2 by omega, err_add]
  exact keccak_stack_bound_of prog s q P ht pt out len rate prior ood S fresh _ cost

private theorem charge_cap (P : Nat) (height : P+4 ≤ 23) :
    ExactZero.loss (P+4) + errE (24*(P+4)+928) ≤ 1503 / (2 : ℝ≥0∞)^128 := by
  have total := add_le_add (ExactZero.loss_le_union (P+4)) (le_refl (errE (24*(P+4)+928)))
  rw [← err_add] at total
  refine total.trans ?_
  simp only [errE, card_E, Nat.cast_pow, Nat.cast_ofNat, ← div_eq_mul_inv]
  apply ENNReal.div_le_div_right
  exact_mod_cast (show P+4+(24*(P+4)+928) ≤ 1503 by omega)

/-- An incorrect padded Keccak replay on the candidate stack can survive a
successful verifier execution with all returned stack claims true with this
probability. The candidate is fixed before sampling. -/
theorem admitted_cap (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (q : Column (verifierLayout prog s).stackLog) (input : PublicInput)
    (W : SignedVerifier.WireProver) (h : List Ev) :
    SignedVerifier.rawExpect W (fun z : Layout × StackObservation => fun _ => indE
      (z.1 = verifierLayout prog s ∧ allHold q z.2.2 ∧ DerivedDigest.wrongReplay prog s q))
      (execution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input)) h ≤
      1503 / (2 : ℝ≥0∞)^128 := by
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  let P := s.τ 5 - 4
  have ht : s.τ 5 = P+4 := (Nat.sub_add_cancel (by omega)).symm
  have hlayer : 2*(P+4)+75 ≤ Fintype.card E := by rw [← ht, card_E]; omega
  apply le_trans _ (show ExactZero.loss (P+4) + errE (24*(P+4)+928) ≤ 1503 / (2 : ℝ≥0∞)^128 from ?_)
  · apply le_trans (SignedVerifier.raw_le _ _ _ _)
    simp only [execution,VerifierProgram.bind_eq,expect_bind]
    apply cap; rintro ⟨layout,rate⟩ hist
    apply cap; intro _ postCommit
    apply cap; intro ood fresh
    apply TablePoint.bus_forms; intro bus t ok
    by_cases same : layout = verifierLayout prog s
    · subst layout
      simp only [VerifierProgram.pure_eq,expect,evaluate,true_and]
      refine le_trans ?_ (stages prog s q P ht hlayer rate ood bus ok (publicInputDigest input) W.decoded t)
      apply le_of_le_of_eq (expect_shift _ _ _ _ _ 0 ?_) (add_zero _)
      intro l r live hist'
      rw [add_zero]
      apply indE_mono
      rintro ⟨held,wrong⟩
      exact ⟨held, fun eq => DerivedDigest.invalid_of_wrong_replay prog s q wrong (ht.symm ▸ eq.2)⟩
    · refine (cap _ _ _ _ 0 ?_).trans zero_le
      intro z t'
      exact (indE_of_not (fun hz => same hz.1)).le
  · exact charge_cap P (ht ▸ hi)


/-- Quantify over all nearby stacks of the word actually committed by the
wire prover at this history. A separating out-of-domain point charges the
Keccak error once for the candidate list at the deployed WHIR threshold. -/
theorem committed_cap (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (W : SignedVerifier.WireProver) (h : List Ev) :
    let μ := (verifierLayout prog s).stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (W.word h)
    SignedVerifier.rawExpect W (fun r : StackObservation => fun _ => indE
      (∃ q ∈ C, allHold q r.2 ∧ DerivedDigest.wrongReplay prog s q))
      (CommitmentSelection.withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + 1503 / (2 : ℝ≥0∞)^128 := by
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  let P := s.τ 5 - 4
  have ht : s.τ 5 = P+4 := (Nat.sub_add_cancel (by omega)).symm
  have degree : 2*(P+4)+75 ≤ Fintype.card E := by rw [← ht, card_E]; omega
  apply CommitmentSelection.committed_digest_of_stages prog s P ht rate adm input W h
  intro q ood bus hf S hist
  exact (stages prog s q P ht degree rate ood bus hf (publicInputDigest input) S hist).trans (charge_cap P (ht ▸ hi))

end AnnexC.StackSurvival
