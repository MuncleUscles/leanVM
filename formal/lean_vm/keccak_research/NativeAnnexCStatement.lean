import NativeAdaptiveSurvival

/-! The exact inequality printed in the Soundness subsection of Annex C at
leanEthereum/leanVM@d3228718029c792de015f75f469624ba2ac8f080,
doc/leanvm/body/c-keccak-gkr.tex lines 143–156. -/
namespace AnnexC.PrintedStatement

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open AnnexC.VerifierBound
open scoped ENNReal

private theorem actual_phase : OpeningReduction.tablePhase [] = keccakPhase := by
  rw [OpeningReduction.table_phase_eq]
  funext layout evs
  exact Substitution.phase_eq layout evs

/-- Keeping the table and Keccak observations gives the executable verifier
back on erasure, for every code list and public input. -/
theorem erasure (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256) :
    (TablePoint.observedExecution keccakPhase check code input).bind (fun _ => .ret ()) =
      verifyExecution check code input := by
  rw [← actual_phase]
  exact OpeningReduction.forget_eq [] check code input

/-- With q_keccak fixed before sampling, bound the mass of returning at this
height with both final claims true while the output equation or Boolean-row
chain fails. The starting state and the 25 reported lanes are in the actual
table transcript. Both inequalities use the same event and field size. -/
theorem soundness (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (col : Nat → K) (input : PublicInput) (W : SignedVerifier.WireProver) (hist : List Ev) :
    let h := s.τ 5
    let bad := SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some h ∧ openings h col z.2.2 ∧ ¬ PublicStatement.holds h col z.2.1.1 z.2.1.2))
      (TablePoint.observedExecution keccakPhase computedBytecodeValue (bytecodeWords prog) (publicInputDigest input)) hist
    bad ≤ ((25*h+926 : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^128 ∧
    bad ≤ ((37*h+902 : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^128 := by
  dsimp only
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  let P := s.τ 5 - 4
  have ht : P+4 = s.τ 5 := Nat.sub_add_cancel (by omega)
  have degree : 2*(P+4)+75 ≤ Fintype.card E := by rw [ht, card_E]; omega
  have bound := (AdaptiveSurvival.equations P col [] computedBytecodeValue (bytecodeWords prog)
    (publicInputDigest input) degree W hist).trans (AdaptiveSurvival.estimate_window P degree).2
  rw [actual_phase, ht] at bound
  refine ⟨bound, bound.trans ?_⟩
  apply ENNReal.div_le_div_right
  exact_mod_cast (show 25*s.τ 5+926 ≤ 37*s.τ 5+902 by omega)

end AnnexC.PrintedStatement
