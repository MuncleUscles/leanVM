import NativeSumcheck
import NativePackQuadratics
import SubmittedPackSurvival

/-! Equality of the portable pack stage to the pinned compressed coefficients,
honest polynomial family, and chi endpoint in leanVM@d3228718. -/
namespace AnnexC.NativePackSurvival
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front
open B_901c4aaf256b7da92eb24c30c5ee973f8c9f6a39e80a69e7b759d75c2af94aec.AnnexC
open B_0e9eee224bb0e97c014be04d7f517877d8423855b4d47fa88f6b086c41268211.AnnexC
open B_817ee1f67ddfe5d23de71352ea2e96846337c35306ae9d136f15ce526bc096b7.AnnexC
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

private theorem native_normalized (T : States) (P : Nat) (s : E) (w pt : List E) :
    WeightedPack.normalizedChi (2^(P+1)) (WeightedPack.planes s (bits T P)) w (kappaAt s) pt =
      NativePackQuadratics.normalizedAt T P s w pt := by
  simp only [WeightedPack.normalizedChi, NativePackQuadratics.normalizedAt, fold_eq]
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

theorem initial (T : States) (P : Nat) (s : E) (w old : List E) (len : old.length = P+1) :
    WeightedPack.weighted (WeightedPack.chi (2^(P+1)) (WeightedPack.planes s (bits T P)) w
      (PackingWeight.scalarSum (PackingWeight.verifierWeights s))) old [] = (Gpoly T P old w).eval s := by
  rw [show WeightedPack.chi (2^(P+1)) (WeightedPack.planes s (bits T P)) w
    (PackingWeight.scalarSum (PackingWeight.verifierWeights s)) = gt T P s w from funext (chi_eq T P s w)]
  exact (weighted_eq T P s w old len old [] rfl (by simp)).trans (FP_nil T P s w old)

theorem packet (b : E × E) (a c x : E) :
    WeightedPackSurvival.packetEval b a c x = polyEval (NativeSumcheck.message a c b) x := by
  simp [WeightedPackSurvival.packetEval,NativeSumcheck.message,polyEval,sumE]

/-- Instantiate the adaptive pack theorem on native states using the shared partial quadratics.
The false initial value is compared directly to the pinned product polynomial. -/
theorem pack_rounds (T : States) (P : Nat) (s : E) (w old : List E) (len : old.length = P+1)
    (m : List E → E → E × E) (c : E) (bad : c ≠ (Gpoly T P old w).eval s) :
    WeightedPackSurvival.game (fun v => v/(kappaAt s)^2) m
      (WeightedPack.normalizedChi (2^(P+1)) (WeightedPack.planes s (bits T P)) w (kappaAt s))
      old [] c ≤ 1 - (1-2/(2 : ℚ)^128)^(P+1) := by
  have wrong := (initial T P s w old len).symm ▸ bad
  simpa only [k_eq] using WeightedPackSurvival.pack_rounds card_E s (bits T P) w old P len m c wrong

private noncomputable def draw : Nat → (List E → ℚ) → ℚ
  | 0, f => f []
  | n+1, f => (∑ x : E, draw n (fun xs => f (x::xs))) / Fintype.card E

private theorem draw_congr (n : Nat) (f g : List E → ℚ)
    (eq : ∀ xs, xs.length = n → f xs = g xs) : draw n f = draw n g := by
  induction n generalizing f g with
  | zero => exact eq [] rfl
  | succ n ih =>
    unfold draw
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact ih _ _ (fun xs len => eq (x::xs) (by simp [len]))

private theorem evaluation (S : NativeSumcheck.Strategy) (finish : E → E) (g : List E → E)
    (weights p : List E) (c : E) :
    draw weights.length (fun xs => if finish (NativeSumcheck.finalValue S weights p c xs) = g (p++xs)
      then 1 else 0) = WeightedPackSurvival.game finish (fun past _ => S past) g weights p c := by
  induction weights generalizing p c with
  | nil => simp [draw,WeightedPackSurvival.game,NativeSumcheck.finalValue]
  | cons a rest ih =>
    simp only [List.length_cons,draw,WeightedPackSurvival.game]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [packet]
    refine Eq.trans ?_ (ih (p++[x]) (polyEval (NativeSumcheck.message a c (S p)) x))
    apply draw_congr
    intro xs _
    simp only [NativeSumcheck.finalValue,List.append_assoc,List.singleton_append]
    split <;> rename_i h <;> simp [h]

open scoped Classical in
/-- The probability of a return of the original verifier program with a
correct normalized terminal chi expression after claiming an incorrect G(s).
The event reads both original wire scalars before sampling the challenge. -/
noncomputable def returned (T : States) (P : Nat) (s : E) (w old : List E)
    (S : NativeSumcheck.Strategy) (c : E) : ℚ := draw old.length fun xs =>
  if ∃ v : E, (sumcheck c 3 (old.map some)).after (NativeSumcheck.events S [] xs) = some (.ret (xs,v)) ∧
    v/(kappaAt s)^2 = NativePackQuadratics.normalizedAt T P s w xs
  then 1 else 0

theorem verifier_pack_rounds (T : States) (P : Nat) (s : E) (w old : List E)
    (len : old.length = P+1) (S : NativeSumcheck.Strategy) (c : E) (bad : c ≠ (Gpoly T P old w).eval s) :
    returned T P s w old S c ≤ 1 - (1-2/(2 : ℚ)^128)^(P+1) := by
  classical
  let g := WeightedPack.normalizedChi (2^(P+1)) (WeightedPack.planes s (bits T P)) w (kappaAt s)
  let finish := fun v : E => v/(kappaAt s)^2
  have eq : returned T P s w old S c = WeightedPackSurvival.game finish (fun p _ => S p) g old [] c := by
    unfold returned
    rw [← evaluation]
    apply draw_congr
    intro xs size
    rw [NativeSumcheck.native_return S old xs [] c size]
    simp [finish,g,native_normalized]
  rw [eq]
  exact pack_rounds T P s w old len (fun p _ => S p) c bad

end AnnexC.NativePackSurvival
