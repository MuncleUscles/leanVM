import Mathlib.Tactic

/-! The integer numerator of the agreement-set error plus permutation transfer at
leanEthereum/leanVM@d3228718029c792de015f75f469624ba2ac8f080. The denominator
is 2^508. Protocol/LeanVMSoundAS.lean:53–57 specifies the first four terms,
Protocol/Errors.lean:36,58,67 gives the query count and permutation term, and
Protocol/EndToEnd/Sound/AgreementExtractor.lean:516 sets rootCap = leanVmCost/2. -/
namespace AnnexC.ExtractionBudget

def remainder (Q : Nat) : Nat :=
  5 * (Q + 13708)^2 * 2^252 + 2^381 + (13708 * 27412) * 2^252 +
    (Q + 13708 * 2^30)^2

def numerator (Q : Nat) : Nat := (Q + 13708) * 2^383 + remainder Q

private theorem remainder_pos (Q : Nat) : 0 < remainder Q := by
  unfold remainder
  positivity

private theorem remainder_lt {Q : Nat} (h : Q + 13708 ≤ 2^64) : remainder Q < 2^383 := by
  have hq : Q ≤ 2^64 := by omega
  unfold remainder
  calc
    _ ≤ 5 * (2^64)^2 * 2^252 + 2^381 + (13708 * 27412) * 2^252 +
          (2^64 + 13708 * 2^30)^2 := by gcongr
    _ < 2^383 := by
      rw [show (2 : Nat)^381 = 2^190 * 2^191 by rw [← pow_add],
        show (2 : Nat)^383 = 2^190 * 2^193 by rw [← pow_add]]
      decide

/-- Exact cutoff of this upper estimate, including the final grind, fresh roots,
and permutation transfer. The converse concerns the estimate alone. -/
theorem cutoff (Q bits : Nat) (lo : 61 ≤ bits) (hi : bits ≤ 125) :
    numerator Q ≤ 2^(508-bits) ↔ Q + 13708 < 2^(125-bits) := by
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
    (numerator Q : ℝ) / 2^508 ≤ 1 / 2^bits ↔ Q + 13708 < 2^(125-bits) := by
  have split : (2 : ℝ)^508 = 2^(508-bits) * 2^bits := by
    rw [← pow_add]
    congr 1
    omega
  have unit : (1 : ℝ) / 2^bits = 2^(508-bits) / 2^508 := by
    rw [split]
    field_simp
  rw [unit,div_le_div_iff_of_pos_right (by positivity)]
  exact_mod_cast cutoff Q bits lo hi

end AnnexC.ExtractionBudget
