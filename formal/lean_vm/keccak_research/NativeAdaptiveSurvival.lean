import NativeLayerSurvival
import ExactZero
import DerivedDigest
import OpeningReduction

/-! Conditional soundness for an entire observed verifier execution. The
instance point comes from the actual table sumcheck. The prover supplies its
25 reported output values after those challenges, and may use their history. -/
namespace AnnexC.AdaptiveSurvival

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open AnnexC.VerifierBound AnnexC.LayerSurvival AnnexC.OpeningReduction
open scoped ENNReal

noncomputable def instanceRate (h : Nat) : Rate :=
  ⟨ExactZero.loss h, ExactZero.survival^h, ExactZero.complement h⟩

/-- Every return with a false public equation and honest openings in the fixed
column, including the table, public-input, Keccak and final opening phases. -/
theorem equations (P : Nat) (col : Nat → K) (rest : List (Option E))
    (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256)
    (hlayer : 2*(P+4)+75 ≤ Fintype.card E) (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) col z.2.2 ∧
        ¬ PublicStatement.holds (P+4) col z.2.1.1 z.2.1.2))
      (TablePoint.observedExecution (tablePhase rest) check code input) hist ≤
      ((instanceRate (P+4)).next (verifierRate P hlayer)).escape := by
  rw [table_phase_eq]
  apply TablePoint.execution_bound P (fun z => openings (P+4) col z.2 ∧
    ¬ PublicStatement.holds (P+4) col z.1.1 z.1.2) check code input W hist
  intro layout bus hh hf fresh
  let r := verifierRate P hlayer
  apply TablePoint.stages_with_survival P col layout bus input hh hf W.decoded fresh _
    (PublicStatement.statement_discrepancy _ _) (ExactZero.loss (P+4))
    (fun δ hn => ExactZero.zero_test δ (P+4) (P+4) [] (by simp) hn) r.survive r.escape
  · rw [add_comm, r.total]
  · intro pt ys plen width initial t
    simpa only [true_implies] using
      LayerSurvival.verifier P col pt ys plen width hlayer W.decoded t initial

theorem closed (P : Nat) (hlayer : 2*(P+4)+75 ≤ Fintype.card E) :
    ((instanceRate (P+4)).next (verifierRate P hlayer)).escape =
      1 - avoid 1^(P+4+1) * (avoid 5 * (avoid (2*(P+4)+75)^12 * avoid 20)) := by
  have zeroCount : (LayerSurvival.counted 0 (Nat.zero_le _)).survive = 1 := by
    simpa only [LayerSurvival.counted, errE, Nat.cast_zero, zero_mul, zero_add] using
      (LayerSurvival.counted 0 (Nat.zero_le _)).total
  have scalar : ExactZero.survival = avoid 1 := ExactZero.native_rate
  rw [Rate.closed]
  simp only [instanceRate, verifierRate, Rate.next, Rate.repeat_survive, zeroCount,
    one_mul, counted_survival, scalar, pow_succ (avoid 1) (P+4), mul_assoc]

private theorem next_le {a b : Rate} {m n : Nat}
    (ha : a.escape ≤ errE m) (hb : b.escape ≤ errE n) :
    (a.next b).escape ≤ errE (m+n) := by
  have survive : b.survive ≤ 1 := le_add_self.trans_eq b.total
  rw [Interactive.err_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left survive zero_le).trans (by simpa using ha)) hb

private theorem loop_le (m : Nat) (hm : m ≤ Fintype.card E) (n : Nat) :
    ((LayerSurvival.counted m hm).repeat n).escape ≤ errE (n*m) := by
  induction n with
  | zero => exact zero_le
  | succ n ih =>
    rw [Rate.repeat, Nat.succ_mul, Nat.add_comm]
    exact next_le (show (LayerSurvival.counted m hm).escape ≤ errE m from le_rfl) ih

/-- The cost of the deployed Keccak segment after the table point has been sampled. -/
theorem verifier_rate_le (P : Nat) (hlayer : 2*(P+4)+75 ≤ Fintype.card E) :
    (verifierRate P hlayer).escape ≤ errE (24*(P+4)+926) := by
  have bound := next_le (a := LayerSurvival.counted 1 (by rw [card_E]; decide)) le_rfl
    (next_le (a := LayerSurvival.counted 5 (by rw [card_E]; decide)) le_rfl
      (next_le (a := LayerSurvival.counted 0 (Nat.zero_le _)) le_rfl
        (next_le (loop_le _ hlayer 12)
          (show (LayerSurvival.counted 20 (by rw [card_E]; decide)).escape ≤ errE 20 from le_rfl))))
  change (verifierRate P hlayer).escape ≤ errE (1+(5+(0+(12*(2*(P+4)+75)+20)))) at bound
  simpa only [show 1+(5+(0+(12*(2*(P+4)+75)+20))) = 24*(P+4)+926 by omega] using bound

/-- Two comparisons about this upper bound. Its terminal opening allowance
alone exceeds 2^-128. The upper comparison proves the branch-exclusive
degree schedule at the real field size. Both inequalities concern the estimate. -/
theorem estimate_window (P : Nat) (hlayer : 2*(P+4)+75 ≤ Fintype.card E) :
    ((2 : ℝ≥0∞)⁻¹)^128 < ((instanceRate (P+4)).next (verifierRate P hlayer)).escape ∧
      ((instanceRate (P+4)).next (verifierRate P hlayer)).escape ≤
        ((25*(P+4)+926 : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^128 := by
  constructor
  · have last : ((2 : ℝ≥0∞)⁻¹)^128 < errE 20 := by
      have exactCost : errE 20 = (20 : ℝ≥0∞) / (2 : ℝ≥0∞)^128 := by
        simp only [errE, card_E, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      rw [exactCost]
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
    exact last.trans_le (le_add_self.trans (le_add_self.trans (le_add_self.trans
      (le_add_self.trans le_add_self))))
  · have x := next_le (a := instanceRate (P+4)) (ExactZero.loss_le_union (P+4))
      (verifier_rate_le P hlayer)
    change ((instanceRate (P+4)).next (verifierRate P hlayer)).escape ≤
      errE ((P+4)+(24*(P+4)+926)) at x
    rw [show (P+4)+(24*(P+4)+926) = 25*(P+4)+926 by omega] at x
    simpa only [errE, card_E, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv] using x

/-- The fixed candidate stack determines its full state and output columns.
Every padded message and path on those rows is covered jointly. The wire
prover's reported outputs in the execution remain fully adaptive. -/
theorem padded_execution (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (q : Column (verifierLayout prog s).stackLog) (rest : List (Option E)) (input : PublicInput)
    (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (s.τ 5) ∧ openings (s.τ 5) (qkOf (verifierLayout prog s) q) z.2.2 ∧
        DerivedDigest.wrongReplay prog s q))
      (TablePoint.observedExecution (tablePhase rest) computedBytecodeValue
        (bytecodeWords prog) (publicInputDigest input)) hist ≤
      1 - avoid 1^(s.τ 5+1) * (avoid 5 * (avoid (2*s.τ 5+75)^12 * avoid 20)) := by
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  let P := s.τ 5 - 4
  have height : P+4 = s.τ 5 := Nat.sub_add_cancel (by omega)
  have hlayer : 2*(P+4)+75 ≤ Fintype.card E := by rw [height, card_E]; omega
  have bound := equations P (qkOf (verifierLayout prog s) q) rest computedBytecodeValue
    (bytecodeWords prog) (publicInputDigest input) hlayer W hist
  rw [closed, height] at bound
  apply le_trans _ bound
  apply DerivedDigest.raw_mono
  intro z _
  apply indE_mono
  rintro ⟨hz, opened, bad⟩
  exact ⟨hz, opened, fun claims => DerivedDigest.invalid_of_wrong_replay prog s q bad claims.2⟩

/-- Uniform cap over the whole header window for the signed execution. -/
theorem admitted_cap (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (q : Column (verifierLayout prog s).stackLog) (rest : List (Option E)) (input : PublicInput)
    (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (s.τ 5) ∧ openings (s.τ 5) (qkOf (verifierLayout prog s) q) z.2.2 ∧
        DerivedDigest.wrongReplay prog s q))
      (TablePoint.observedExecution (tablePhase rest) computedBytecodeValue
        (bytecodeWords prog) (publicInputDigest input)) hist ≤ 1501 / (2 : ℝ≥0∞)^128 := by
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  have height : s.τ 5 - 4 + 4 = s.τ 5 := Nat.sub_add_cancel (by omega)
  have cap := (estimate_window (s.τ 5-4) (by rw [height, card_E]; omega)).2
  rw [closed, height] at cap
  refine (padded_execution prog s ha q rest input W hist).trans (cap.trans ?_)
  apply ENNReal.div_le_div_right
  exact_mod_cast (show 25 * s.τ 5 + 926 ≤ 1501 by omega)

end AnnexC.AdaptiveSurvival
