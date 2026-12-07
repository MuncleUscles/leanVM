module

public import PackingBridge
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.Ring

/-! Degree of the literal Boolean-wire polynomial for the full-width projection mask. -/

@[expose] public section
namespace AnnexC.Rmfe

open Polynomial

variable {R : Type} [CommRing R]

private noncomputable def diagonal (R : Type) [CommRing R] (n : Nat) : Polynomial R :=
  parityGate (List.replicate n X)

private theorem diagonal_zero : diagonal R 0 = 0 := rfl

private theorem diagonal_succ (n : Nat) :
    diagonal R (n + 1) = X + diagonal R n - (X * diagonal R n + X * diagonal R n) := by
  change xorGate X (diagonal R n) = _
  unfold xorGate
  ring

private theorem coeff_succ (n k : Nat) :
    (diagonal R (n + 1)).coeff (k + 1) = (if k = 0 then 1 else 0) +
      (diagonal R n).coeff (k + 1) - ((diagonal R n).coeff k + (diagonal R n).coeff k) := by
  rw [diagonal_succ]
  simp [Polynomial.coeff_X]

private theorem coeff_above (n k : Nat) (h : n < k) : (diagonal R n).coeff k = 0 := by
  induction n generalizing k with
  | zero => simp [diagonal_zero]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [coeff_succ, ite_eq_right (by omega), ih k (by omega), ih (k + 1) (by omega)]
      simp

private theorem coeff_top (n : Nat) : (diagonal R (n + 1)).coeff (n + 1) = (-2 : R) ^ n := by
  induction n with
  | zero => simp [diagonal_succ, diagonal_zero]
  | succ n ih =>
    rw [coeff_succ, ite_eq_right (by omega), coeff_above (n + 1) (n + 2) (by omega), ih, pow_succ]
    ring

private theorem map_constant {α β : Type} (l : List α) (b : β) :
    l.map (fun _ => b) = List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih, List.replicate_succ]

/-- In the native characteristic, the pinned projection is ordinary field addition.
On the diagonal its 47 terms sum to the input itself. -/
theorem native_projection_diagonal [CharP R 2] (x : R) :
    projected List.sum (fun _ => x) (1 : Fin 16) = x := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  have h47 : (47 : R) = 1 := by
    calc
      (47 : R) = 23 * 2 + 1 := by ring
      _ = 1 := by rw [h2]; simp
  unfold projected
  rw [map_constant, show (projectionInputs (1 : Fin 16)).length = 47 by decide]
  rw [List.sum_replicate, nsmul_eq_mul, Nat.cast_ofNat, h47, one_mul]

/-- In the actual second projection mask all 47 coefficient wires participate. On
the diagonal where each wire is the indeterminate X, the degree-47 coefficient of
the literal XOR-gate implementation is (-2)^46 in the target ring. -/
theorem projection_one_coeff :
    (projected parityGate (fun _ => (X : Polynomial R)) (1 : Fin 16)).coeff 47 = (-2 : R)^46 := by
  unfold projected
  rw [map_constant]
  have h : (projectionInputs (1 : Fin 16)).length = 47 := by decide
  rw [h]
  exact coeff_top 46

/-- This coefficient survives reduction modulo the KoalaBear prime. -/
theorem koalaBear_projection_coeff :
    (projected parityGate (fun _ => (X : Polynomial (ZMod 2130706433))) (1 : Fin 16)).coeff 47 =
      (33521406 : ZMod 2130706433) := by
  rw [projection_one_coeff]
  decide

private theorem projection_degree_of_nonzero (hn : (-2 : R)^46 ≠ 0) :
    (projected parityGate (fun _ => (X : Polynomial R)) (1 : Fin 16)).natDegree = 47 := by
  apply Nat.le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    unfold projected
    rw [map_constant, show (projectionInputs (1 : Fin 16)).length = 47 by decide]
    exact coeff_above 47 k hk
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [projection_one_coeff]
    exact hn

/-- The literal gate polynomial on the diagonal has exact degree 47 over the base prime. -/
theorem koalaBear_projection_degree :
    (projected parityGate (fun _ => (X : Polynomial (ZMod 2130706433))) (1 : Fin 16)).natDegree = 47 :=
  projection_degree_of_nonzero (by decide)

/-- The literal gate translation of the pinned all-ones projection has exact
diagonal degree 47 even in the quintic quotient used by the blueprint. -/
theorem koalaBear5_projection_degree :
    (projected parityGate (fun _ => (X : Polynomial KoalaBear5)) (1 : Fin 16)).natDegree = 47 := by
  let f : Polynomial (ZMod 2130706433) := X^5 + X^2 - 1
  have hm : f.Monic := by dsimp [f]; monicity!
  have hd : f.degree = 5 := by dsimp [f]; compute_degree!
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos hm (hd ▸ (by decide : (0 : WithBot Nat) < 5))
  have hn : (-2 : ZMod 2130706433)^46 ≠ 0 := by decide
  have hn' : (-2 : KoalaBear5)^46 ≠ 0 := by
    intro he
    apply hn
    apply hinj
    simpa only [map_pow, map_neg, map_ofNat, map_zero] using he
  exact projection_degree_of_nonzero hn'

end AnnexC.Rmfe
