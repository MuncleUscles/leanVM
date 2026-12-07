module

public import CertifiedQuintic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Polynomial.Roots

/-! Support of the pinned verifier's two-lane challenges under a reversible
data encoding. The bound below is for a uniform pair after the polynomial is fixed. -/

@[expose] public section
namespace AnnexC.Challenge

open Polynomial Wave3.PCS
open scoped Classical

abbrev Native := Fin (2^64) × Fin (2^64)
abbrev Target := AdjoinRoot koalabearQuinticPoly

local instance : Fact (Irreducible koalabearQuinticPoly) := ⟨quintic_irreducible⟩

/-- In the verifier's serialization, lane zero contributes the low 64 bits. -/
def nativeRank : Native ≃ Fin (2^128) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

theorem nativeRank_lanes (lo hi : UInt64) :
    (nativeRank (lo.toFin, hi.toFin)).val = lo.toNat + 2^64 * hi.toNat := rfl

/-- Enumerate the quotient by the five base-p digits of its unique reduced
representative, starting with the constant coefficient. -/
noncomputable def targetRank : Target ≃ Fin (koalaBearPrime^5) :=
  (AdjoinRoot.powerBasisAux' quintic_monic).equivFun.toEquiv |>.trans
    (((finCongr quintic_natDegree).arrowCongr (ZMod.finEquiv koalaBearPrime).symm.toEquiv).trans
      finFunctionFinEquiv)

def widen : Fin (2^128) ↪ Fin (koalaBearPrime^5) where
  toFun := Fin.castLE (by decide)
  inj' _ _ h := Fin.ext (congrArg (fun z : Fin (koalaBearPrime^5) => z.val) h)

noncomputable def encode : Native ↪ Target :=
  nativeRank.toEmbedding.trans (widen.trans targetRank.symm.toEmbedding)

theorem encode_rank (lanes : Native) :
    (targetRank (encode lanes)).val = (nativeRank lanes).val := by
  change (targetRank (targetRank.symm (widen (nativeRank lanes)))).val = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem encodable_iff (z : Target) :
    (∃ lanes, encode lanes = z) ↔ (targetRank z).val < 2^128 := by
  constructor
  · rintro ⟨x, rfl⟩
    exact encode_rank x ▸ (nativeRank x).isLt
  · intro h
    let i : Fin (2^128) := ⟨(targetRank z).val, h⟩
    refine ⟨nativeRank.symm i, targetRank.injective (Fin.ext ?_)⟩
    rw [encode_rank, Equiv.apply_symm_apply]

theorem native_support_size : (Finset.univ.map encode).card = 2^128 := by
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  decide

/-- Every event on a fixed-length tape has exactly as many preimages as
accepted representations. Events may depend on all previous challenges. -/
noncomputable def encodeTape (n : Nat) : (Fin n → Native) ↪ (Fin n → Target) where
  toFun t i := encode (t i)
  inj' _ _ h := funext fun i => encode.injective (congrFun h i)

theorem tape_event_count (n : Nat) (event : (Fin n → Target) → Prop) :
    ((Finset.univ.map (encodeTape n)).filter event).card =
      (Finset.univ.filter fun t => event (encodeTape n t)).card := by
  rw [Finset.filter_map, Finset.card_map]
  rfl

private theorem root_count {F W : Type} [CommRing F] [IsDomain F] [Fintype W]
    (e : W ↪ F) (f : Polynomial F) (hf : f ≠ 0) :
    (Finset.univ.filter fun t => f.eval (e t) = 0).card ≤ f.natDegree := by
  let bad := Finset.univ.filter fun t => f.eval (e t) = 0
  change bad.card ≤ _
  rw [← Finset.card_map (f := e) (s := bad)]
  apply Polynomial.card_le_degree_of_subset_roots
  intro z hz
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hz
  exact (Polynomial.mem_roots hf).mpr ((Finset.mem_filter.mp (show t ∈ bad from ht)).2)

/-- A nonzero univariate polynomial in the actual certified quintic field
vanishes at at most its degree many of the 2^128 possible encoded lane pairs. -/
theorem encoded_root_count (f : Polynomial Target) (hf : f ≠ 0) :
    (Finset.univ.filter fun t : Native => f.eval (encode t) = 0).card ≤ f.natDegree :=
  root_count encode f hf

/-- A degree-one test with its root in the encoded support shows why the
univariate root-count denominator for uniform lane pairs is exactly 2^128. -/
theorem linear_test_count (a : Native) :
    (Finset.univ.filter fun t : Native =>
      (X - C (encode a) : Polynomial Target).eval (encode t) = 0).card = 1 := by
  have h : (Finset.univ.filter fun t : Native =>
      (X - C (encode a) : Polynomial Target).eval (encode t) = 0) = {a} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_sub, eval_X, eval_C,
      sub_eq_zero, EmbeddingLike.apply_eq_iff_eq, Finset.mem_singleton]
  rw [h, Finset.card_singleton]

/-- The data encoding cannot preserve addition, multiplication and one as a
field embedding. This holds for every characteristic-two scalar type. -/
theorem no_binary_scalar_map (R : Type) [Semiring R] [CharP R 2] (e : R →+* Target) : False := by
  have binary_two : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have zero2 : (2 : Target) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg e binary_two
  have eq : AdjoinRoot.of koalabearQuinticPoly (2 : KoalaBear) =
      AdjoinRoot.of koalabearQuinticPoly 0 := by simpa only [map_ofNat, map_zero] using zero2
  exact (by decide : (2 : KoalaBear) ≠ 0) ((AdjoinRoot.of koalabearQuinticPoly).injective eq)

end AnnexC.Challenge
