import NativeBinding

namespace AnnexC.ExactZero
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

/-- The probability of avoiding one specified scalar on an independent native draw. -/
noncomputable def survival : ℝ≥0∞ := ((Fintype.card E - 1 : Nat) : ℝ≥0∞) * (Fintype.card E : ℝ≥0∞)⁻¹

/-- Accumulated probability of hitting one bad scalar at a step, charged only to
paths whose discrepancy remained nonzero in all prior steps. -/
noncomputable def loss : Nat → ℝ≥0∞
  | 0 => 0
  | k+1 => loss k + errE 1 * survival^k

theorem split_one : errE 1 + survival = 1 := by
  have pos : 0 < Fintype.card E := Fintype.card_pos
  have eq : (1 : ℝ≥0∞) + ((Fintype.card E - 1 : Nat) : ℝ≥0∞) = Fintype.card E := by
    exact_mod_cast (show 1 + (Fintype.card E - 1) = Fintype.card E by omega)
  unfold errE survival
  rw [Nat.cast_one,←add_mul,eq]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast pos.ne') (by finiteness)

theorem complement (k : Nat) : loss k + survival^k = 1 := by
  induction k with
  | zero => simp [loss]
  | succ k ih =>
    calc
      _ = loss k + (errE 1 + survival) * survival^k := by rw [loss,pow_succ]; ring
      _ = 1 := by rw [split_one,one_mul,ih]

theorem loss_closed (k : Nat) : loss k = 1 - survival^k := by
  have one : survival ≤ 1 := (le_add_self : survival ≤ errE 1 + survival).trans_eq split_one
  have finite : survival^k ≠ ⊤ := ne_of_lt ((pow_le_one₀ zero_le one).trans_lt ENNReal.one_lt_top)
  rw [←complement k,ENNReal.add_sub_cancel_right finite]

theorem native_rate : survival = ((2^128-1 : Nat) : ℝ≥0∞) / (2:ℝ≥0∞)^128 := by
  norm_num [survival,card_E,div_eq_mul_inv]

theorem loss_le_union (k : Nat) : loss k ≤ errE k := by
  have one : survival ≤ 1 := (le_add_self : survival ≤ errE 1 + survival).trans_eq split_one
  induction k with
  | zero => simp [loss,errE]
  | succ k ih =>
    calc
      loss (k+1) = loss k + errE 1 * survival^k := rfl
      _ ≤ errE k + errE 1 * 1 := add_le_add ih (mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le one) zero_le)
      _ = errE (k+1) := by simp [errE,add_mul]

theorem normalized (h : Nat) : loss h + errE (24*h+938) =
    (1 - (((2^128-1 : Nat) : ℝ≥0∞) / (2:ℝ≥0∞)^128)^h) +
      ((24*h+938 : Nat) : ℝ≥0∞) / (2:ℝ≥0∞)^128 := by
  simp only [loss_closed,native_rate,errE,card_E,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv]

private theorem bounded (Q : List E → Prop) (k : Nat) (acc : List E) :
    Native.draw (fun r => indE (Q r)) k acc ≤ 1 := by
  induction k generalizing acc with
  | zero => exact indE_le_one _
  | succ k ih => exact avgE_le_one fun r => ih (acc++[r])

private theorem aff (f : E → ℝ≥0∞) (x b : ℝ≥0∞) :
    avgE (fun c => f c * x + b) ≤ avgE f * x + b := by
  have hc := avgE_le_of_le (f := fun _ => b) (c := b) fun _ => le_rfl
  calc
    _ = avgE f * x + avgE (fun _ => b) := by
      unfold avgE
      rw [sum_add_distrib,←sum_mul,mul_add,mul_assoc]
    _ ≤ _ := add_le_add le_rfl hc

theorem zero_test (δ : Nat → E) (h k : Nat) (acc : List E) (len : acc.length + k = h)
    (active : ¬ ZeroOn δ acc h) :
    Native.draw (fun pt => indE (ZeroOn δ pt h)) k acc ≤ loss k := by
  induction k generalizing acc with
  | zero => change indE (ZeroOn δ acc h) ≤ 0; rw [indE_of_not active]
  | succ k ih =>
    let Z := fun r => ZeroOn δ (acc++[r]) h
    have escape := zeroOn_escape δ (show acc.length < h by omega) active
    calc
      _ ≤ avgE (fun c => indE (Z c) * survival^k + loss k) := by
        apply avgE_mono
        intro c
        by_cases hit : Z c
        · rw [indE_of hit,one_mul,add_comm,complement]
          exact bounded _ k _
        · rw [indE_of_not hit,zero_mul,zero_add]
          apply ih _ _ hit
          simp only [List.length_append,List.length_singleton]
          omega
      _ ≤ avgE (fun c => indE (Z c)) * survival^k + loss k := aff _ _ _
      _ ≤ errE 1 * survival^k + loss k := add_le_add (mul_le_mul_of_nonneg_right escape zero_le) le_rfl
      _ = loss (k+1) := add_comm _ _

end AnnexC.ExactZero
