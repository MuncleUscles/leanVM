import NativeBusWalk

namespace AnnexC.BusWalk
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- Some recorded permutation input has the carried capacity of the new state. -/
def sharedCap (log : Edges) (u : KeccakState) : Prop :=
  ∃ x ∈ log.map Prod.fst, Rom.capOf x = Rom.capOf u

private theorem cached_input {A : Type} [DecidableEq A] (log : List (A × A)) (x : A)
    (cached : Common.forwardLookup log x ≠ none) : x ∈ log.map Prod.fst := by
  induction log with
  | nil => exact False.elim (cached rfl)
  | cons e l ih =>
    by_cases same : e.1 = x
    · simp [same]
    · have h : Common.forwardLookup l x ≠ none := by simpa [Common.forwardLookup,same] using cached
      exact List.mem_cons_of_mem _ (ih h)

theorem bus_cached (log : Edges) (u : KeccakState) (y b : E)
    (hit : Common.forwardLookup log (busInput u y b) ≠ none) : sharedCap log u :=
  ⟨busInput u y b, cached_input log _ hit, Rom.capOf_duplexInput _⟩

private theorem cap_single (c : Fin 9 → UInt64) :
    (∑ u : KeccakState, Rom.ind (Rom.capOf u = c)) / Fintype.card KeccakState =
      (2:ℝ≥0∞)⁻¹ ^ 576 := by
  have h := Rom.sum_snd_div Rom.capEquiv fun c' => Rom.ind (c' = c)
  simp only [Rom.capEquiv_snd] at h
  rw [h]
  have one : (∑ t : Fin 9 → UInt64, Rom.ind (t = c)) = 1 := by
    rw [Fintype.sum_eq_single c (fun _ ne => Rom.ind_of_not ne),Rom.ind_of rfl]
  rw [one,Fintype.card_fun,Fintype.card_fin,Rom.card_uint64,←pow_mul,Nat.cast_pow,
    Nat.cast_ofNat,one_div,ENNReal.inv_pow]

theorem fresh_cap (log : Edges) (x : KeccakState) {H : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length ≤ H) (room : H < population KeccakState) :
    ∑ u, forwardMass log x u * Rom.ind (sharedCap ((x,u)::log) u) ≤ repeatCharge H := by
  let C := (x :: log.map Prod.fst).map Rom.capOf
  let hit := fun u => sharedCap ((x,u)::log) u
  have pt (u : KeccakState) : Rom.ind (hit u) ≤ (C.map (fun c => Rom.ind (Rom.capOf u = c))).sum := by
    apply (Rom.ind_mono (q:=∃ c ∈ C, Rom.capOf u = c) ?_).trans (Rom.ind_exists_le C _)
    rintro ⟨v,hv,eq⟩
    exact ⟨_,List.mem_map_of_mem hv,eq.symm⟩
  apply (dominated log x fresh hlen room (fun u => Rom.ind (hit u))).trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    _ ≤ (∑ u, (C.map (fun c => Rom.ind (Rom.capOf u = c))).sum) / Fintype.card KeccakState := by
      exact ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ => pt u) _
    _ = (C.map (fun c => (∑ u : KeccakState, Rom.ind (Rom.capOf u = c)) / Fintype.card KeccakState)).sum := by
      rw [Rom.sum_list_sum_comm,div_eq_mul_inv,←List.sum_map_mul_right]
      simp only [div_eq_mul_inv]
    _ ≤ (C.length : ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576 :=
      Rom.list_sum_le _ _ _ (fun c _ => (cap_single c).le)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast (show C.length ≤ H+1 by simpa [C] using Nat.add_le_add_right hlen 1)

noncomputable def lastDraw : Nat → KeccakState → M KeccakState
  | 0, x => perm x
  | n+1, x => do
    let u ← perm x
    lastDraw n (nextInput u)

theorem fresh_mean (log : Edges) (x : KeccakState) (fresh : Common.forwardLookup log x = none)
    (pay : KeccakState × Edges → ℝ≥0∞) :
    mean ((perm x).run log) pay = ∑ u, forwardMass log x u * pay (u,(x,u)::log) := by
  let base := Common.uniformAvoiding (log.map Prod.snd)
  have link : (perm x).run log = (fun u => (u,(x,u)::log)) <$> base := by
    simp only [perm,Common.lazyRandomPermutation,StateT.run,StateT.mk,fresh,base]
  have point (u : KeccakState) : forwardMass log x u = Pr{let v ← base}[v=u] := by
    change Pr{let v ← (perm x).run log}[v.1=u] = _
    rw [link,prEvent_map]
  rw [link,mean,OracleComp.tsum_prEvent_map_mul,tsum_fintype]
  simp only [point]

theorem mean_cap {A : Type} (x : ProbComp A) (f : A → ℝ≥0∞) (b : ℝ≥0∞)
    (bounded : ∀ a, f a ≤ b) : mean x f ≤ b := by
  unfold mean
  calc
    _ ≤ ∑' a, Pr{let v ← x}[v=a] * b := tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (bounded a) zero_le
    _ = _ := by rw [ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]

/-- Joint probability that the *final* capacity hits the accumulated input
log. A repeat on any earlier squeeze is charged at the first possible hit. -/
theorem last_collision (n : Nat) (log : Edges) (x : KeccakState) {H : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length+n ≤ H) (room : H < population KeccakState) :
    mean ((lastDraw n x).run log) (fun p => Rom.ind (sharedCap p.2 p.1)) ≤
      ((n+1 : Nat):ℝ≥0∞) * repeatCharge H := by
  induction n generalizing log x with
  | zero =>
    rw [lastDraw,fresh_mean log x fresh]
    simpa using fresh_cap log x fresh hlen room
  | succ n ih =>
    let f := fun p : KeccakState × Edges => Rom.ind (sharedCap p.2 p.1)
    let k := ((n+1 : Nat):ℝ≥0∞) * repeatCharge H
    let hit := fun u => Common.forwardLookup ((x,u)::log) (nextInput u) ≠ none
    rw [lastDraw,StateT.run_bind]
    change mean (((perm x).run log) >>= _) f ≤ _
    rw [show ∀ {A B : Type} (a : ProbComp A) (g : A → ProbComp B) (h : B → ℝ≥0∞),
      mean (a >>= g) h = mean a (fun z => mean (g z) h) from fun a g h => OracleComp.tsum_prEvent_bind_mul ..]
    rw [fresh_mean log x fresh]
    calc
      _ ≤ ∑ u, forwardMass log x u * (Rom.ind (hit u) + k) := by
        apply Finset.sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ zero_le
        by_cases fr : Common.forwardLookup ((x,u)::log) (nextInput u) = none
        · rw [Rom.ind_of_not (show ¬ hit u from fun no => no fr),zero_add]
          exact ih _ _ fr (by simp only [List.length_cons]; omega)
        · rw [Rom.ind_of (show hit u from fr)]
          exact (mean_cap _ f 1 (fun _ => Rom.ind_le_one _)).trans le_self_add
      _ = (∑ u, forwardMass log x u * Rom.ind (hit u)) + k := by
        simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,normalized,one_mul]
      _ ≤ repeatCharge H + k := add_le_add (next_repeat log x fresh (by omega) room) le_rfl
      _ = _ := by dsimp [k]; push_cast; ring

end AnnexC.BusWalk
