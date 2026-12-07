import NativeKeccakRowAssignment
import ScoredExtractionBudget

/-! Query thresholds for the production extractor and the assigned Keccak rows.
The numerical certificate uses the unrounded agreement-set estimate at d3228718.
These are upper bounds for the native single-permutation experiment. -/
namespace AnnexC.NativeExtractionBudget

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Whir.Sound LeanVM.Rpm
open AnnexC.AgreementStack OracleComp OracleSpec
open B_14600851bdf4d4d2537812da3ba8d9851fa1c2e4758506dae75618e62e67fd1a.AnnexC.ExtractionBudget
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512
private theorem native_roots : Sound.rootCap = 27412 := by decide

private noncomputable def expanded (Q : Nat) : ℝ :=
  (Q+13708) * ((2:ℝ)⁻¹^125 + 5*(Q+13708)/2^256) +
    (2:ℝ)⁻¹^127 + 13708*(27412*(2^256:ℝ)⁻¹) +
    ((Q:ℝ)+13708*2^30)^2/2^508

private noncomputable def components (n v roots perm : Nat) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * ((2:ℝ≥0∞)⁻¹^125 + ((5*n : Nat) : ℝ≥0∞)/2^256) +
    (2:ℝ≥0∞)⁻¹^127 + (v:ℝ≥0∞)*((roots:ℝ≥0∞)*(2^256:ℝ≥0∞)⁻¹) +
    (perm:ℝ≥0∞)^2/2^508

private theorem component_value (n v roots perm : Nat) :
    (components n v roots perm).toReal =
      (n:ℝ) * ((2:ℝ)⁻¹^125 + ((5*n : Nat) : ℝ)/2^256) +
        (2:ℝ)⁻¹^127 + (v:ℝ)*((roots:ℝ)*(2^256:ℝ)⁻¹) +
        (perm:ℝ)^2/2^508 := by
  unfold components
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_div,
    ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]

private theorem to_real (Q : Nat) :
    (soundnessErrorAS Q + rpmError (Q + verifierPermCalls)).toReal = expanded Q := by
  change (components (Q+13708) 13708 Sound.rootCap (Q+13708*2^30)).toReal = _
  rw [native_roots,component_value]
  unfold expanded
  push_cast
  ring

private theorem scale_real (Q : Nat) : expanded Q = (numerator Q : ℝ)/2^508 := by
  unfold expanded numerator remainder
  push_cast
  norm_num
  ring

/-- Substituting the four native terms and the permutation transfer gives the
same rational number as the integer certificate. -/
theorem native_value (Q : Nat) :
    (soundnessErrorAS Q + rpmError (Q + verifierPermCalls)).toReal =
      (numerator Q : ℝ) / 2^508 := (to_real Q).trans (scale_real Q)

/-- Tight classification of the budgets for which the upstream estimate itself
certifies a requested number of bits. -/
theorem native_cutoff (Q b : Nat) (lo : 61 ≤ b) (hi : b ≤ 125) :
    soundnessErrorAS Q + rpmError (Q + verifierPermCalls) ≤ ((2 : ℝ≥0∞)⁻¹)^b ↔
      Q + 13708 < 2^(125-b) := by
  have finite : soundnessErrorAS Q + rpmError (Q + verifierPermCalls) ≠ ⊤ := by
    unfold soundnessErrorAS rpmError
    rw [native_roots]
    finiteness
  rw [← ENNReal.toReal_le_toReal finite (by finiteness),native_value]
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,one_div,inv_pow]
    using real_cutoff Q b lo hi

/-- Preserve the exact bound before leanVM rounds its verifier query allocation
up to a power of two. This observes the same production extractor and selected
committed stack as AgreementPermutation. -/
theorem unrounded (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[AgreementStack.absent z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  have hb := AgreementStack.permutation_bound_coins newtonNearDecoder budget
  rw [← map_soundnessExperiment,prEvent_map] at hb
  rw [Substitution.experiment_eq]
  refine (prEvent_mono _ _ _ ?_).trans hb
  rintro z ⟨accepted,missing⟩
  refine ⟨accepted,?_⟩
  rintro ⟨x,selected,hx⟩
  obtain ⟨near,s,hs,eq,q,hq,hm,rows,t,run,rep,valid,da⟩ := hx
  exact missing ⟨x,selected,⟨near,s,hs,eq,q,hq,hm,rows,t,run,rep,valid,da⟩,
    t,run,AgreementStack.production selected run⟩

theorem assigned_rows (A : RandomPermutationAdversary) (Q b : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q)
    (lo : 61 ≤ b) (hi : b ≤ 125) (calls : Q+13708 < 2^(125-b)) :
    Pr{let z ← Substitution.experiment A}[NativeKeccakRowAssignment.lacksAssignment z] ≤
      ((2 : ℝ≥0∞)⁻¹)^b :=
  (prEvent_mono _ _ _ (fun z hz => CommittedRows.absent_of_lacks
    (NativeKeccakRowAssignment.lacksRows_of z hz))).trans
      ((unrounded A Q budget).trans ((native_cutoff Q b lo hi).mpr calls))

/-- The two concrete limits for the same row-assignment event. -/
theorem row_thresholds (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    (Q ≤ 2675 → Pr{let z ← Substitution.experiment A}[NativeKeccakRowAssignment.lacksAssignment z] ≤
      ((2 : ℝ≥0∞)⁻¹)^111) ∧
    (Q ≤ 1034867 → Pr{let z ← Substitution.experiment A}[NativeKeccakRowAssignment.lacksAssignment z] ≤
      ((2 : ℝ≥0∞)⁻¹)^105) := by
  constructor
  · intro h
    exact assigned_rows A Q 111 budget (by decide) (by decide) (by norm_num; omega)
  · intro h
    exact assigned_rows A Q 105 budget (by decide) (by decide) (by norm_num; omega)

end AnnexC.NativeExtractionBudget
