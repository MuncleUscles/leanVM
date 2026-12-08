import NativeFreshOpening
import VCVio.OracleComp.EvalDist.Sum
import LeanVM.Protocol.Compile.Rom.Extract

namespace AnnexC.FreshOod
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

theorem normalized {W : Type} [Fintype W] [DecidableEq W] [SampleableType W]
    (log : Common.PermutationEdges W) (x : W) : ∑ u, forwardMass log x u = 1 := by
  let act := (Common.lazyRandomPermutation (.forward x)).run log
  have eq := OracleComp.tsum_prEvent_eq_one (Prod.fst <$> act)
  simpa only [forwardMass,act,prEvent_map,tsum_fintype] using eq

private theorem cached_mem {A : Type} [DecidableEq A] (log : Common.PermutationEdges A) (y : A)
    (h : Common.forwardLookup log y ≠ none) : y ∈ log.map Prod.fst := by
  induction log with
  | nil => exact False.elim (h rfl)
  | cons e l ih =>
    by_cases same : e.1 = y
    · simp [same]
    · have h' : Common.forwardLookup l y ≠ none := by simpa [Common.forwardLookup,same] using h
      exact List.mem_cons_of_mem _ (ih h')

/-- Nine independent 64-bit capacity lanes at a uniform state. -/
private theorem cap_single (c : Fin 9 → UInt64) :
    (∑ u : KeccakState, Rom.ind (Rom.capOf u = c)) / Fintype.card KeccakState =
      (2:ℝ≥0∞)⁻¹ ^ 576 := by
  have h := Rom.sum_snd_div Rom.capEquiv fun c' => Rom.ind (c' = c)
  simp only [Rom.capEquiv_snd] at h
  rw [h]
  have one : (∑ c' : Fin 9 → UInt64, Rom.ind (c' = c)) = 1 := by
    rw [Fintype.sum_eq_single c (fun _ ne => Rom.ind_of_not ne),Rom.ind_of rfl]
  rw [one,Fintype.card_fun,Fintype.card_fin,Rom.card_uint64,←pow_mul,Nat.cast_pow,
    Nat.cast_ofNat,one_div,ENNReal.inv_pow]

noncomputable def repeatCharge (H : Nat) := correction KeccakState H *
  (((H+1 : Nat) : ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576)

/-- A newly sampled state can lead to any previously used input (including
the query just answered) only if its capacity matches an input capacity. -/
theorem next_repeat (log : Edges) (x : KeccakState) {H : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length ≤ H) (room : H < population KeccakState) :
    ∑ u, forwardMass log x u * Rom.ind (Common.forwardLookup ((x,u)::log) (nextInput u) ≠ none) ≤
      repeatCharge H := by
  let C := (x :: log.map Prod.fst).map Rom.capOf
  let hit := fun u => Common.forwardLookup ((x,u)::log) (nextInput u) ≠ none
  have pt (u : KeccakState) : Rom.ind (hit u) ≤ (C.map (fun c => Rom.ind (Rom.capOf u = c))).sum := by
    apply (Rom.ind_mono (q:=∃ c ∈ C, Rom.capOf u = c) ?_).trans (Rom.ind_exists_le C _)
    intro hu
    have mem : nextInput u ∈ x :: log.map Prod.fst := cached_mem ((x,u)::log) _ hu
    exact ⟨Rom.capOf (nextInput u), List.mem_map_of_mem mem, (Rom.capOf_duplexInput ⟨u,[],none⟩).symm⟩
  apply (dominated log x fresh hlen room (fun u => Rom.ind (hit u))).trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    _ ≤ (∑ u, (C.map (fun c => Rom.ind (Rom.capOf u = c))).sum) / Fintype.card KeccakState := by
      rw [div_eq_mul_inv,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact Finset.sum_le_sum fun u _ => pt u
    _ = (C.map (fun c => (∑ u : KeccakState, Rom.ind (Rom.capOf u = c)) / Fintype.card KeccakState)).sum := by
      rw [Rom.sum_list_sum_comm,div_eq_mul_inv,←List.sum_map_mul_right]
      simp only [div_eq_mul_inv]
    _ ≤ (C.length : ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576 :=
      Rom.list_sum_le _ _ _ (fun c _ => (cap_single c).le)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast (show C.length ≤ H+1 by simpa [C] using Nat.add_le_add_right hlen 1)

/-- Probability of the *first* repeated input among the next n squeezes,
measured immediately before the present fresh permutation call. -/
noncomputable def firstRepeat : Nat → Edges → KeccakState → ℝ≥0∞
  | 0, _, _ => 0
  | n+1, log, x => ∑ u, forwardMass log x u *
      (if Common.forwardLookup ((x,u)::log) (nextInput u) = none then
        firstRepeat n ((x,u)::log) (nextInput u) else 1)

theorem repeat_bound (n : Nat) (log : Edges) (x : KeccakState) {H : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length+n ≤ H)
    (room : H < population KeccakState) :
    firstRepeat n log x ≤ (n:ℝ≥0∞) * repeatCharge H := by
  induction n generalizing log x with
  | zero => simp [firstRepeat]
  | succ n ih =>
    let hit := fun u => Common.forwardLookup ((x,u)::log) (nextInput u) ≠ none
    let d := repeatCharge H
    calc
      _ ≤ ∑ u, forwardMass log x u * (Rom.ind (hit u) + (n:ℝ≥0∞)*d) := by
        apply Finset.sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ zero_le
        by_cases f : Common.forwardLookup ((x,u)::log) (nextInput u) = none
        · rw [ite_eq_left f,Rom.ind_of_not (show ¬ hit u from fun h => h f),zero_add]
          exact ih _ _ f (by simp only [List.length_cons]; omega)
        · rw [ite_eq_right f,Rom.ind_of (show hit u from f)]
          exact le_self_add
      _ = (∑ u, forwardMass log x u * Rom.ind (hit u)) + (n:ℝ≥0∞)*d := by
        simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,normalized,one_mul]
      _ ≤ d + (n:ℝ≥0∞)*d := add_le_add (next_repeat log x fresh (by omega) room) le_rfl
      _ = _ := by push_cast; ring

end AnnexC.FreshOod
