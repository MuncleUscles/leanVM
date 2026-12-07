import NativeQuerySoundness
import Mathlib.Tactic

/-! Exact bit thresholds for the signed executed-row event over a single random
permutation. The arithmetic follows the published ExtractionBudget.lean
certificate with the newly proved complete-verifier count. These thresholds
classify the value of the upper estimate; the probability may be smaller. -/
namespace AnnexC.NativeQueryThreshold

open LeanVM LeanVM.Protocol LeanVM.Protocol.EndToEnd LeanVM.Rpm AnnexC.NativeQuerySoundness
open OracleComp OracleSpec
open scoped ENNReal

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 512

def remainder (Q : Nat) : Nat :=
  5 * (Q + 13102)^2 * 2^252 + 2^381 + (13102 * 27412) * 2^252 +
    (Q + 13102 * 2^30)^2

def numerator (Q : Nat) : Nat := (Q + 13102) * 2^383 + remainder Q

private theorem remainder_pos (Q : Nat) : 0 < remainder Q := by
  unfold remainder
  positivity

private theorem remainder_lt {Q : Nat} (h : Q + 13102 ≤ 2^64) : remainder Q < 2^383 := by
  have hq : Q ≤ 2^64 := by omega
  unfold remainder
  calc
    _ ≤ 5 * (2^64)^2 * 2^252 + 2^381 + (13102 * 27412) * 2^252 +
          (2^64 + 13102 * 2^30)^2 := by gcongr
    _ < 2^383 := by
      rw [show (2 : Nat)^381 = 2^190 * 2^191 by rw [← pow_add],
        show (2 : Nat)^383 = 2^190 * 2^193 by rw [← pow_add]]
      decide

/-- Exact cutoff of this upper estimate, including the final grind, fresh roots,
and permutation transfer. The converse concerns the estimate alone. -/
theorem cutoff (Q bits : Nat) (lo : 61 ≤ bits) (hi : bits ≤ 125) :
    numerator Q ≤ 2^(508-bits) ↔ Q + 13102 < 2^(125-bits) := by
  have scale : 2^(508-bits) = 2^(125-bits) * (2^383 : Nat) := by
    rw [← pow_add]
    congr 1
    omega
  rw [scale]
  constructor
  · intro h
    by_contra! contra
    have lead := Nat.mul_le_mul_right (2^383) contra
    have pos := remainder_pos Q
    unfold numerator at h
    omega
  · intro h
    have width : (2 : Nat)^(125-bits) ≤ 2^64 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have tail := remainder_lt (h.le.trans width)
    have step := Nat.mul_le_mul_right (2^383) (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at step
    exact (Nat.add_le_add_left tail.le _).trans step

theorem real_cutoff (Q bits : Nat) (lo : 61 ≤ bits) (hi : bits ≤ 125) :
    (numerator Q : ℝ) / 2^508 ≤ 1 / 2^bits ↔ Q + 13102 < 2^(125-bits) := by
  have split : (2 : ℝ)^508 = 2^(508-bits) * 2^bits := by
    rw [← pow_add]
    congr 1
    omega
  have unit : (1 : ℝ) / 2^bits = 2^(508-bits) / 2^508 := by
    rw [split]
    field_simp
  rw [unit,div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast cutoff Q bits lo hi

private theorem native_roots : Sound.rootCap = 27412 := by decide

private noncomputable def expanded (Q : Nat) : ℝ :=
  (Q+13102) * ((2:ℝ)⁻¹^125 + 5*(Q+13102)/2^256) +
    (2:ℝ)⁻¹^127 + 13102*(27412*(2^256:ℝ)⁻¹) +
    ((Q:ℝ)+13102*2^30)^2/2^508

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
    (oracleError Q + rpmError (Q + 13102 * 2^30)).toReal = expanded Q := by
  change (components (Q+13102) 13102 Sound.rootCap (Q+13102*2^30)).toReal = _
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
    (oracleError Q + rpmError (Q + 13102 * 2^30)).toReal =
      (numerator Q : ℝ) / 2^508 := (to_real Q).trans (scale_real Q)

/-- Tight classification of the budgets for which the upstream estimate itself
certifies a requested number of bits. -/
theorem native_cutoff (Q b : Nat) (lo : 61 ≤ b) (hi : b ≤ 125) :
    oracleError Q + rpmError (Q + 13102 * 2^30) ≤ ((2 : ℝ≥0∞)⁻¹)^b ↔
      Q + 13102 < 2^(125-b) := by
  have finite : oracleError Q + rpmError (Q + 13102 * 2^30) ≠ ⊤ := by
    unfold oracleError rpmError
    rw [native_roots]
    finiteness
  rw [← ENNReal.toReal_le_toReal finite (by finiteness),native_value]
  simpa only [ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,one_div,inv_pow]
    using real_cutoff Q b lo hi


theorem assigned_at (A : RandomPermutationAdversary) (Q b : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q)
    (lo : 61 ≤ b) (hi : b ≤ 125) (calls : Q + 13102 < 2^(125-b)) :
    Pr{let z ← Substitution.experiment A}[NativeKeccakRowAssignment.lacksAssignment z] ≤
      ((2 : ℝ≥0∞)⁻¹)^b :=
  (assigned_rows A Q budget).trans ((native_cutoff Q b lo hi).mpr calls)

/-- The cutoff in the old estimate at 111 bits was 2675 queries. -/
theorem row_thresholds (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    (Q ≤ 3281 → Pr{let z ← Substitution.experiment A}[NativeKeccakRowAssignment.lacksAssignment z] ≤
      ((2 : ℝ≥0∞)⁻¹)^111) ∧
    (Q ≤ 1035473 → Pr{let z ← Substitution.experiment A}[NativeKeccakRowAssignment.lacksAssignment z] ≤
      ((2 : ℝ≥0∞)⁻¹)^105) := by
  constructor
  · intro h
    exact assigned_at A Q 111 budget (by decide) (by decide) (by norm_num; omega)
  · intro h
    exact assigned_at A Q 105 budget (by decide) (by decide) (by norm_num; omega)

end AnnexC.NativeQueryThreshold
