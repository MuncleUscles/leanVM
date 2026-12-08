import NativeBusAdaptiveHeader
namespace AnnexC.HeaderRisk
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

noncomputable def walk : List (KeccakState → KeccakState) → KeccakState → M KeccakState
  | [], x => perm x
  | g :: gs, x => do let u ← perm x; walk gs (g u)

private theorem cached_input {A : Type} [DecidableEq A] (log : List (A × A)) (x : A)
    (cached : Common.forwardLookup log x ≠ none) : x ∈ log.map Prod.fst := by
  induction log with
  | nil => exact False.elim (cached rfl)
  | cons e l ih =>
    by_cases same : e.1 = x
    · simp [same]
    · have h : Common.forwardLookup l x ≠ none := by simpa [Common.forwardLookup,same] using cached
      exact List.mem_cons_of_mem _ (ih h)

theorem one_hit (g : KeccakState → KeccakState) (keep : ∀ u, Rom.capOf (g u) = Rom.capOf u)
    (log : Edges) (x : KeccakState) {H : Nat} (fresh : Common.forwardLookup log x = none)
    (hlen : log.length ≤ H) (room : H < population KeccakState) :
    (∑ u, forwardMass log x u * Rom.ind (Common.forwardLookup ((x,u)::log) (g u) ≠ none)) ≤ repeatCharge H := by
  apply le_trans _ (fresh_cap log x fresh hlen room)
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact Rom.ind_mono (fun hit => ⟨g u,cached_input _ _ hit,keep u⟩)
theorem bounded_walk (fs : List (KeccakState → KeccakState)) (log : Edges) (x : KeccakState) {H : Nat}
    (keep : ∀ f ∈ fs, ∀ u, Rom.capOf (f u) = Rom.capOf u)
    (fresh : Common.forwardLookup log x = none) (hlen : log.length+fs.length ≤ H) (room : H < population KeccakState) :
    mean ((walk fs x).run log) (fun p => Rom.ind (sharedCap p.2 p.1)) ≤
      ((fs.length+1 : Nat):ℝ≥0∞) * repeatCharge H := by
  induction fs generalizing log x with
  | nil =>
    rw [walk,fresh_mean log x fresh]
    simpa using fresh_cap log x fresh (by simpa using hlen) room
  | cons g fs ih =>
    let f := fun p : KeccakState × Edges => Rom.ind (sharedCap p.2 p.1)
    let k := ((fs.length+1 : Nat):ℝ≥0∞) * repeatCharge H
    let hit := fun u => Common.forwardLookup ((x,u)::log) (g u) ≠ none
    rw [walk,StateT.run_bind]
    change mean (((perm x).run log) >>= _) f ≤ _
    rw [show ∀ {A B : Type} (a : ProbComp A) (g : A → ProbComp B) (h : B → ℝ≥0∞),
      mean (a >>= g) h = mean a (fun z => mean (g z) h) from fun a g h => OracleComp.tsum_prEvent_bind_mul ..]
    rw [fresh_mean log x fresh]
    calc
      _ ≤ ∑ u, forwardMass log x u * (Rom.ind (hit u) + k) := by
        apply Finset.sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ zero_le
        by_cases fr : Common.forwardLookup ((x,u)::log) (g u) = none
        · rw [Rom.ind_of_not (show ¬ hit u from fun no => no fr),zero_add]
          exact ih _ _ (fun f hf u => keep f (by simp [hf]) u) fr (by simp only [List.length_cons] at hlen ⊢; omega)
        · rw [Rom.ind_of (show hit u from fr)]
          exact (mean_cap _ f 1 (fun _ => Rom.ind_le_one _)).trans le_self_add
      _ = (∑ u, forwardMass log x u * Rom.ind (hit u)) + k := by
        simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,normalized,one_mul]
      _ ≤ repeatCharge H + k := add_le_add (one_hit g (keep g (by simp)) log x fresh (by simp at hlen; omega) room) le_rfl
      _ = _ := by dsimp [k]; push_cast; ring


theorem header_walk (iv d : Digest256) (a b : Four) : seededHeader iv d a b =
    walk [fun u => headerInput u a, fun u => headerInput u b] (seedInput iv d) := by
  rfl

/-- Up to three charged transitions from a fresh seed input, even with a nonempty
initial permutation log. The first nonce may depend on the full completed header. -/
theorem header_nonce_hit (iv d : Digest256) (a b : Four) (lo hi : E) (choose : KeccakState → Edges → E)
    (log : Edges) {H : Nat} (fresh : Common.forwardLookup log (seedInput iv d) = none)
    (hlen : log.length+2 ≤ H) (room : H < population KeccakState) :
    mean ((seededHeader iv d a b).run log) (fun p => Rom.ind
      (Common.forwardLookup p.2 (nonceInput p.1 lo hi (choose p.1 p.2)) ≠ none)) ≤ 3 * repeatCharge H := by
  let fs : List (KeccakState → KeccakState) := [fun u => headerInput u a, fun u => headerInput u b]
  have keep : ∀ f ∈ fs, ∀ u, Rom.capOf (f u) = Rom.capOf u := by
    intro f hf u
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl <;> exact Rom.capOf_duplexInput _
  rw [header_walk]
  apply le_trans _ (bounded_walk fs log _ keep fresh hlen room)
  apply mean_le
  intro p _
  exact Rom.ind_mono (fun hit => ⟨_,cached_input _ _ hit,Rom.capOf_duplexInput _⟩)
end AnnexC.HeaderRisk
