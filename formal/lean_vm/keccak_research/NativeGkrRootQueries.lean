import NativeGkrRootBoundary

namespace AnnexC.GkrTransfer.Pow.RootQueries
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.BusFloor
open AnnexC.GkrTransfer.Pow.RootBoundary
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Forward : OracleSpec KeccakState := fun _ => KeccakState

def intact (old : Edges) (root : Digest256) (live : Edges) : Prop :=
  (∀ a b, Common.forwardLookup old a = some b → Common.forwardLookup live a = some b) ∧
  noHit old root (Common.forwardLookup live)

private theorem push_intact (old live : Edges) (root : Digest256) (x u : KeccakState)
    (ok : intact old root live) (fresh : Common.forwardLookup live x = none)
    (miss : ¬marked old root u) : intact old root ((x,u)::live) := by
  constructor
  · intro a b seen
    have eq := ok.1 _ _ seen
    have ne : x ≠ a := by rintro rfl; rw [fresh] at eq; contradiction
    simpa [Common.forwardLookup,ne] using eq
  · intro a b seen hit
    by_cases same : x = a
    · subst a
      have eq : u = b := by simpa [Common.forwardLookup] using seen
      exact False.elim (miss (eq ▸ hit))
    · exact ok.2 a b (by simpa [Common.forwardLookup,same] using seen) hit

/-- All fresh answers of an adaptive forward-oracle computation run through
the same lazy permutation as the byte verifier. The initial root, cached edges
and target set are fixed across this continuation. -/
theorem extension_risk {α : Type} (A : OracleComp Forward α) (old : Edges) (root : Digest256)
    (N H : Nat) (budget : IsTotalQueryBound A N) (live : Edges) (ok : intact old root live)
    (len : live.length + N ≤ H) (room : H < population KeccakState) :
    mean ((simulateQ (spec:=Forward) perm A).run live) (fun p => Rom.ind (¬ intact old root p.2)) ≤
      (N:ℝ≥0∞) * (correction KeccakState H * charge old.length) := by
  let c := correction KeccakState H * charge old.length
  let pay := fun p : α × Edges => Rom.ind (¬ intact old root p.2)
  change mean _ pay ≤ (N:ℝ≥0∞)*c
  induction A using OracleComp.inductionOn generalizing N live with
  | pure a =>
    simp [pay,mean_ret,Rom.ind_of_not (not_not_intro ok)]
  | query_bind x k ih =>
    rw [isTotalQueryBound_query_bind_iff] at budget
    obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1,by omega⟩
    have bnd (u) : IsTotalQueryBound (k u) n := by simpa using budget.2 u
    have qsim : simulateQ (spec:=Forward) perm (liftM (OracleSpec.query (spec:=Forward) x) : OracleComp Forward KeccakState) = perm x := by simp [OracleSpec.query]
    simp only [simulateQ_bind,qsim,StateT.run_bind]
    cases hit : Common.forwardLookup live x with
    | some u =>
      have same : (perm x).run live = pure (u,live) := by
        simp [perm,Common.lazyRandomPermutation,StateT.run,StateT.mk,hit]
      rw [same,pure_bind]
      exact (ih u n (bnd u) live ok (by omega)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) zero_le)
    | none =>
      rw [mean_seq,fresh_mean live x hit]
      calc
        _ ≤ ∑ u, forwardMass live x u * (Rom.ind (marked old root u) + (n:ℝ≥0∞)*c) := by
          apply Finset.sum_le_sum
          intro u _
          apply mul_le_mul_of_nonneg_left _ zero_le
          by_cases h : marked old root u
          · rw [Rom.ind_of h]
            exact (mean_cap _ pay 1 (fun _ => Rom.ind_le_one _)).trans le_self_add
          · rw [Rom.ind_of_not h,zero_add]
            exact ih u n (bnd u) _ (push_intact old live root x u ok hit h) (by simp; omega)
        _ = (∑ u, forwardMass live x u * Rom.ind (marked old root u)) + (n:ℝ≥0∞)*c := by
          simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,normalized,one_mul]
        _ ≤ c + (n:ℝ≥0∞)*c := add_le_add (fresh_mark old live root x hit (by omega) room) le_rfl
        _ = _ := by push_cast; ring

/-- A changed WHIR word is covered even when the path, row and position are
selected after all the queries. The estimate applies to the entire word. -/
theorem changed_word {α : Type} (A : OracleComp Forward α) (old : Edges) (root : Digest256)
    (ht w N H : Nat) (budget : IsTotalQueryBound A N)
    (len : old.length+N ≤ H) (room : H < population KeccakState) :
    mean ((simulateQ (spec:=Forward) perm A).run old) (fun p => Rom.ind (
      Rom.extract (RootWord.hashAt old) root ht w ≠ Rom.extract (RootWord.hashAt p.2) root ht w)) ≤
      (N:ℝ≥0∞)*(correction KeccakState H * charge old.length) := by
  have initial : intact old root old := ⟨fun _ _ h => h,fun _ _ h _ => h⟩
  apply le_trans _ (extension_risk A old root N H budget old initial len room)
  apply mean_le
  intro p _
  apply Rom.ind_mono
  intro ne ok
  exact ne (word_stable old root _ ok.1 ok.2 ht w)

end AnnexC.GkrTransfer.Pow.RootQueries
