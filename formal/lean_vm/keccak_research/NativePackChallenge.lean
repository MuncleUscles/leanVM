import SubmittedPackingWeight
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.BigOperators

/-! Boolean packs at the native packing challenge, leanVM d3228718.
The encoder is the 16 by 24 bit table in Statement/Verifier/Keccak.lean:33–37.
The sampled weights at lines 90–95 and 116–119 come from the credited packing bundle. -/
namespace AnnexC.PackChallenge

open Polynomial
open B_0e9eee224bb0e97c014be04d7f517877d8423855b4d47fa88f6b086c41268211.AnnexC.PackingWeight
open scoped BigOperators

abbrev Bit := ZMod 2

private theorem small_divisor (d : Nat) (small : d ≤ 23) (divides : d ∣ 128) : d ∣ 16 := by
  have check : ∀ i : Fin 24, i.val ∣ 128 → i.val ∣ 16 := by decide
  exact check ⟨d, by omega⟩ divides

/-- All binary polynomials of degree at most 23 are separated at once outside
the fixed points of the sixteenth Frobenius in the native 128-bit field. -/
theorem subfield_of_root {F : Type} [Field F] [Fintype F] [Algebra Bit F]
    (card : Fintype.card F = 2^128) (s : F) (p : Polynomial Bit)
    (pn : p ≠ 0) (deg : p.natDegree ≤ 23) (root : aeval s p = 0) :
    s^(2^16 : Nat) = s := by
  let m := minpoly Bit s
  have integ : IsIntegral Bit s := isAlgebraic_iff_isIntegral.mp ⟨p, pn, root⟩
  have irr : Irreducible m := minpoly.irreducible integ
  have md : m.natDegree ≤ 23 := (natDegree_le_of_dvd (minpoly.dvd Bit s root) pn).trans deg
  have big : m ∣ X^(Nat.card Bit ^ 128) - X := by
    apply minpoly.dvd Bit s
    simp [Nat.card_eq_fintype_card, ZMod.card, ← card, FiniteField.pow_card]
  have small := small_divisor m.natDegree md (irr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X big)
  have dn := irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp small
  have van : aeval s (X^(Nat.card Bit ^ 16) - X : Polynomial Bit) = 0 :=
    (minpoly.dvd_iff.mp dn)
  simpa [Nat.card_eq_fintype_card, ZMod.card, sub_eq_zero] using van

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

end AnnexC.PackChallenge
