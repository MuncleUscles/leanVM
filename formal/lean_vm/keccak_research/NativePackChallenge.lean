import SubmittedPackingWeight
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.BigOperators

/-! Boolean packs at the native packing challenge, leanVM d3228718.
The encoder is the 16 by 24 bit table in Statement/Verifier/Keccak.lean:33–37.
The sampled weights at lines 90–95 and 116–119 come from the credited packing bundle. -/
namespace AnnexC.PackChallenge

open Polynomial hiding eval
open B_0e9eee224bb0e97c014be04d7f517877d8423855b4d47fa88f6b086c41268211.AnnexC.PackingWeight
open scoped BigOperators

abbrev Bit := ZMod 2

private theorem small_divisor (d : Nat) (small : d ≤ 23) (divides : d ∣ 128) : d ∣ 16 := by
  have check : ∀ i : Fin 24, i.val ∣ 128 → i.val ∣ 16 := by decide
  exact check ⟨d, by omega⟩ divides

/-- Use a symbolic extension degree when converting from a minimal-polynomial
divisibility statement to a Frobenius period. -/
private theorem period {F : Type} [Field F] [Algebra Bit F] (s : F)
    (integral : IsIntegral Bit s) (n : Nat) :
    (minpoly Bit s).natDegree ∣ n ↔ s^(2^n) = s := by
  have irr := minpoly.irreducible integral
  rw [irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, minpoly.dvd_iff]
  simp only [map_sub, map_pow, aeval_X, sub_eq_zero]
  rw [Nat.card_eq_fintype_card, ZMod.card]

private theorem root_period {F : Type} [Field F] [Fintype F] [Algebra Bit F]
    (s : F) (p : Polynomial Bit) (pn : p ≠ 0) (root : aeval s p = 0)
    (n k : Nat) (card : Fintype.card F = 2^n)
    (shorten : ∀ d ≤ p.natDegree, d ∣ n → d ∣ k) : s^(2^k) = s := by
  have integral : IsIntegral Bit s := isAlgebraic_iff_isIntegral.mp ⟨p, pn, root⟩
  have deg : (minpoly Bit s).natDegree ≤ p.natDegree := natDegree_le_of_dvd (minpoly.dvd Bit s root) pn
  have fixed : s^(2^n) = s := card ▸ FiniteField.pow_card s
  exact (period s integral k).mp (shorten _ deg ((period s integral n).mpr fixed))

/-- All binary polynomials of degree at most 23 are separated at once outside
the fixed points of the sixteenth Frobenius in the native 128-bit field. -/
theorem subfield_of_root {F : Type} [Field F] [Fintype F] [Algebra Bit F]
    (card : Fintype.card F = 2^128) (s : F) (p : Polynomial Bit)
    (pn : p ≠ 0) (deg : p.natDegree ≤ 23) (root : aeval s p = 0) :
    s^(2^16 : Nat) = s :=
  root_period s p pn root 128 16 card (fun d hd => small_divisor d (hd.trans deg))

def encoder : Matrix (Fin 24) (Fin 16) Bit :=
  fun j i => if (masks.getD i.val 0).testBit j.val then 1 else 0

def decoder : Matrix (Fin 16) (Fin 24) Bit :=
  let rows : List Nat := [0x1, 0x9d4f, 0xabd9, 0xa71b, 0xb459, 0x62bf, 0x517d, 0xf773, 0xf854, 0x159d, 0xf9fb, 0x247c, 0x42e5, 0xfdf3, 0xd5e4, 0x8604]
  fun i j => if (rows.getD i.val 0).testBit j.val then 1 else 0

private theorem left_inverse : decoder * encoder = 1 := by decide +kernel

theorem encoder_injective : Function.Injective encoder.mulVec := by
  intro u v h
  have eq := congrArg decoder.mulVec h
  simpa only [Matrix.mulVec_mulVec, left_inverse, Matrix.one_mulVec] using eq

noncomputable def packedPolynomial (v : Fin 16 → Bit) : Polynomial Bit :=
  ∑ j : Fin 24, monomial j.val (encoder.mulVec v j)

private theorem coefficient (v : Fin 16 → Bit) (j : Fin 24) :
    (packedPolynomial v).coeff j = encoder.mulVec v j := by
  classical
  rw [packedPolynomial, finsetSum_coeff, Finset.sum_eq_single j]
  · simp [coeff_monomial]
  · intro i _ ne
    rw [coeff_monomial]
    exact Finsupp.single_eq_of_ne (fun eq => ne (Fin.ext eq.symm))
  · simp

private theorem degree (v : Fin 16 → Bit) : (packedPolynomial v).natDegree ≤ 23 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  simp only [packedPolynomial, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  rw [coeff_monomial]
  exact Finsupp.single_eq_of_ne (show n ≠ j.val by omega)

/-- At every challenge outside the 65,536-element subfield, one evaluation
separates all Boolean inputs of the pinned packing simultaneously. -/
theorem injective_at {F : Type} [Field F] [Fintype F] [Algebra Bit F]
    (card : Fintype.card F = 2^128) (s : F) (outside : s^(2^16 : Nat) ≠ s) :
    Function.Injective (fun v => aeval s (packedPolynomial v)) := by
  intro u v eq
  have h : packedPolynomial u = packedPolynomial v := by
    by_contra ne
    apply outside
    apply subfield_of_root card s (packedPolynomial u - packedPolynomial v) (sub_ne_zero.mpr ne)
    · exact (natDegree_sub_le _ _).trans (max_le (degree u) (degree v))
    · rw [map_sub, sub_eq_zero]
      exact eq
  apply encoder_injective
  funext j
  simpa only [coefficient] using congrArg (fun p : Polynomial Bit => p.coeff j) h

private theorem append_bit {F : Type} [Field F] (s : F) (bs : List Bool) (b : Bool) :
    eval s (bs ++ [b]) = eval s bs + s^bs.length * (if b then 1 else 0) := by
  induction bs with
  | nil => simp [eval]
  | cons c cs ih =>
    simp only [List.cons_append, eval, List.length_cons, pow_succ, ih]
    ring

private theorem from_bits {F : Type} [Field F] (s : F) (m n : Nat) :
    eval s ((List.range n).map m.testBit) =
      ∑ j ∈ Finset.range n, (if m.testBit j then (1:F) else 0) * s^j := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, append_bit, ih, Finset.sum_range_succ]
    simp [mul_comm]

private theorem coordinate {F : Type} [Field F] (s : F) (i : Fin 16) :
    (verifierWeights s).getD i.val 0 =
      ∑ j : Fin 24, (if (masks.getD i.val 0).testBit j.val then (1:F) else 0) * s^j.val := by
  have bounded : i.val < masks.length := i.isLt
  rw [code_eq, weights, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem bounded]
  change eval s (bits masks[i.val]) = _
  rw [show masks.getD i.val 0 = masks[i.val] from by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem bounded]]
  rw [bits, from_bits]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

/-- The linear combination uses the actual table of powers and its mask lookups
from lines 90–95, as transcribed in credited bundle #271. -/
noncomputable def packedValue {F : Type} [Field F] [Algebra Bit F] (s : F) (v : Fin 16 → Bit) : F :=
  ∑ i : Fin 16, algebraMap Bit F (v i) * (verifierWeights s).getD i.val 0

private theorem evaluation {F : Type} [Field F] [Algebra Bit F] (s : F) (v : Fin 16 → Bit) :
    aeval s (packedPolynomial v) = packedValue s v := by
  simp only [packedPolynomial, map_sum, aeval_monomial, Matrix.mulVec, dotProduct, map_mul]
  rw [Finset.sum_comm]
  unfold packedValue
  apply Finset.sum_congr rfl
  intro i _
  rw [coordinate, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [encoder]
  split <;> simp

/-- Filter a finite challenge space with a single classical decision procedure. -/
noncomputable def challenges {F : Type} [Fintype F] (bad : F → Prop) : Finset F :=
  @Finset.filter F bad (fun s => Classical.propDecidable (bad s)) Finset.univ

open scoped Classical in
private theorem count_fixed {F : Type} [Field F] [Fintype F] (n : Nat) (large : 1 < n)
    (bad : F → Prop) (fixed : ∀ s, bad s → s^n = s) :
    (challenges bad).card ≤ n := by
  classical
  let p : Polynomial F := X^n - X
  have pn : p ≠ 0 := X_pow_sub_X_ne_zero large
  have subset : challenges bad ⊆ p.roots.toFinset := by
    intro s hs
    apply Multiset.mem_toFinset.mpr
    rw [mem_roots pn]
    simpa only [p, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero] using fixed s (Finset.mem_filter.mp (show s ∈ (challenges bad) from hs)).2
  exact (Finset.card_le_card subset).trans <| (Multiset.toFinset_card_le _).trans <|
    p.card_roots'.trans (natDegree_X_pow_sub_X large).le

open scoped Classical in
/-- Count a challenge once if any distinct Boolean packs coincide. The inputs
may be selected after the challenge. This counts only the Boolean encoder. -/
theorem verifier_pack_separation {F : Type} [Field F] [Fintype F] [Algebra Bit F]
    (card : Fintype.card F = 2^128) :
    (∀ s : F, s^(2^16 : Nat) ≠ s → Function.Injective (packedValue s)) ∧
    (challenges (fun s : F => ¬Function.Injective (packedValue s))).card ≤ 2^16 := by
  classical
  have good (s : F) (out : s^(2^16 : Nat) ≠ s) : Function.Injective (packedValue s) := by
    intro u v eq
    exact injective_at card s out (by simpa only [evaluation] using eq)
  have enough : 1 < (2:Nat)^16 := by decide
  refine ⟨good, count_fixed (F := F) (2^16) enough (fun s : F => ¬Function.Injective (packedValue s)) ?_⟩
  intro s bad
  by_contra out
  exact bad (good s out)

end AnnexC.PackChallenge
