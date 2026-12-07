import NativeSumcheck
import SubmittedPackQuadratics

/-! Equality of the portable pack stage to the pinned compressed coefficients,
honest polynomial family, and chi endpoint in leanVM@d3228718. -/
namespace AnnexC.NativePackQuadratics
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front
open B_901c4aaf256b7da92eb24c30c5ee973f8c9f6a39e80a69e7b759d75c2af94aec.AnnexC
open B_0e9eee224bb0e97c014be04d7f517877d8423855b4d47fa88f6b086c41268211.AnnexC
open Finset

private theorem powers_eq (s a : E) (n : Nat) :
    PackingWeight.powersFrom a s n = powersFrom a s n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [PackingWeight.powersFrom,powersFrom,ih]

private theorem weights_eq (s : E) : PackingWeight.verifierWeights s = keccakInstanceWeights s := by
  unfold PackingWeight.verifierWeights keccakInstanceWeights powers
  rw [powers_eq]
  rfl

private theorem k_eq (s : E) :
    PackingWeight.scalarSum (PackingWeight.verifierWeights s) = kappaAt s := by
  rw [weights_eq]
  exact kappa_eq s

def bits (T : States) (P j z i : Nat) := Lb (stAt T P z i) j

private theorem planes_eq (T : States) (P : Nat) (s : E) (j z : Nat) :
    WeightedPack.planes s (bits T P) j z = Shat0 T P s z j := by
  rw [WeightedPack.planes, weights_eq, Shat0]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [keccakInstanceWeights_getD s (Finset.mem_range.mp hi)]
  rfl

private theorem eq_weight (pt : List E) (z : Nat) : WeightedPack.eqWeight pt z = eqAt pt z := by
  induction pt generalizing z with
  | nil => rfl
  | cons r rs ih => simp only [WeightedPack.eqWeight, eqAt_cons, ih]

private theorem fold_eq (T : States) (P : Nat) (s : E) (j : Nat) (pt : List E) :
    WeightedPack.fold (2^(P+1)) (WeightedPack.planes s (bits T P) j) pt = Shat T P s j pt := by
  simp only [WeightedPack.fold,Shat,eq_weight,planes_eq]

private theorem chi_eq (T : States) (P : Nat) (s : E) (w pt : List E) :
    WeightedPack.chi (2^(P+1)) (WeightedPack.planes s (bits T P)) w
      (PackingWeight.scalarSum (PackingWeight.verifierWeights s)) pt = gt T P s w pt := by
  simp only [WeightedPack.chi,gt,fold_eq,k_eq]
  rfl

private theorem weighted_eq (T : States) (P : Nat) (s : E) (w old : List E)
    (len : old.length = P+1) (rest p : List E) (drop : old.drop p.length = rest)
    (size : p.length+rest.length = old.length) :
    WeightedPack.weighted (gt T P s w) rest p = FP T P s w old p := by
  induction rest generalizing p with
  | nil =>
    exact (FP_full T P s w old p len (by simpa [len] using size)).symm
  | cons a rest ih =>
    have hlt : p.length < old.length := by simp only [List.length_cons] at size; omega
    have head : old[p.length] = a := by
      have h := congrArg List.head? drop
      simpa only [List.head?_cons, List.head?_drop, List.getElem?_eq_getElem hlt, Option.some.injEq] using h
    have tail (x : E) : old.drop (p++[x]).length = rest := by
      simp only [List.length_append,List.length_singleton,← List.drop_drop,drop,List.drop_one]
      rfl
    have count (x : E) : (p++[x]).length + rest.length = old.length := by
      simp only [List.length_append,List.length_singleton]; simp only [List.length_cons] at size; omega
    rw [WeightedPack.weighted, ih _ (tail 0) (count 0), ih _ (tail 1) (count 1)]
    have split := (FP_eqFamily P s w (fun _ : Unit => T) old len () p hlt).2
    simpa only [WeightedPack.interpolate,head] using split.symm

/-- Normalize each native post-linear state evaluation before applying χ. -/
noncomputable def normalizedAt (T : States) (P : Nat) (s : E) (w pt : List E) : E :=
  ∑ j ∈ range 1600, w.getD j 0 * (Shat T P s j pt / kappaAt s +
    (1+Shat T P s (keccakAlong j 1) pt/kappaAt s)*(Shat T P s (keccakAlong j 2) pt/kappaAt s))

private theorem normalized_eq (T : States) (P : Nat) (s : E) (w pt : List E) :
    WeightedPack.normalizedChi (2^(P+1)) (WeightedPack.planes s (bits T P)) w
      (PackingWeight.scalarSum (PackingWeight.verifierWeights s)) pt = normalizedAt T P s w pt := by
  simp only [WeightedPack.normalizedChi, normalizedAt, fold_eq, k_eq]
  rfl

/-- At every remaining pack coordinate of the pinned FP, one coefficient triple
represents both the native raw partial sum and the folded normalized state. -/
theorem native (T : States) (P : Nat) (s : E) (w old pre : List E)
    (len : old.length = P+1) (next : pre.length < old.length) :
    kappaAt s ≠ 0 ∧ ∃ a b c : E, ∀ x : E,
      FP T P s w old (pre++[x]) = a+(b+c*x)*x ∧
      WeightedPack.weighted (normalizedAt T P s w) (old.drop (pre.length+1)) (pre++[x]) =
        (a+(b+c*x)*x)/(kappaAt s)^2 := by
  classical
  obtain ⟨nz,a,b,c,coef⟩ := WeightedPack.partial_quadratic card_E s (bits T P) w P
    pre (old.drop (pre.length+1)) []
  rw [k_eq s] at nz
  refine ⟨nz, a, b, c, fun x => ?_⟩
  obtain ⟨raw,normalized⟩ := coef x
  rw [show WeightedPack.chi (2^(P+1)) (WeightedPack.planes s (bits T P)) w
    (PackingWeight.scalarSum (PackingWeight.verifierWeights s)) = gt T P s w from funext (chi_eq T P s w)] at raw
  rw [show WeightedPack.normalizedChi (2^(P+1)) (WeightedPack.planes s (bits T P)) w
    (PackingWeight.scalarSum (PackingWeight.verifierWeights s)) = normalizedAt T P s w
      from funext (normalized_eq T P s w), k_eq s] at normalized
  have drop : old.drop (pre++[x]).length = old.drop (pre.length+1) := by simp
  have size : (pre++[x]).length + (old.drop (pre.length+1)).length = old.length := by
    simp only [List.length_append, List.length_singleton, List.length_drop]
    omega
  exact ⟨(weighted_eq T P s w old len _ _ drop size).symm.trans raw, normalized⟩

end AnnexC.NativePackQuadratics
