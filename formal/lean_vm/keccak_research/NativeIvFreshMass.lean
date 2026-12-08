import SubmittedIvWalk
import NativeIvRoot
namespace AnnexC.IvDistribution
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash
open OracleComp OracleSpec MeasureTheory Finset
open scoped ENNReal
set_option maxRecDepth 8192
local notation "C" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.available

abbrev inputs (log : Edges) := (log.map Prod.fst).toFinset
abbrev outputs (log : Edges) := (log.map Prod.snd).toFinset

theorem hit_iff (log : Edges) (x : KeccakState) :
    Common.forwardLookup log x ≠ none ↔ x ∈ inputs log := by
  induction log with
  | nil => simp [Common.forwardLookup,inputs]
  | cons p log ih =>
    by_cases h : p.1 = x
    · simp [Common.forwardLookup,h,inputs]
    · simpa [Common.forwardLookup,h,inputs,Ne.symm h] using ih

theorem live_eq (log : Edges) :
    (univ.filter (fun y : KeccakState => y ∉ log.map Prod.snd)) = C (outputs log) := by
  ext u
  simp [B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.available,outputs]

private theorem same_card_fraction (a b c d : Finset KeccakState) (ac : a=c) (bd : b=d) :
    (a.card:ℝ≥0∞) / b.card = (c.card:ℝ≥0∞) / d.card := by rw [ac,bd]

private theorem inside (log : Edges) (u : KeccakState) : u ∈ C (outputs log) ↔ u ∉ log.map Prod.snd := by
  simp [B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.available,outputs]

private theorem singleton_fraction {A : Type} [DecidableEq A] (T V : Finset A) (u : A)
    (same : ∀ v, v ∈ T ↔ (v ∈ V ∧ v = u)) :
    (T.card : ℝ≥0∞) / V.card = if u ∈ V then (V.card : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hu : u ∈ V
  · have eq : T = {u} := by
      ext v
      rw [same,mem_singleton]
      exact ⟨And.right,fun e => ⟨e ▸ hu,e⟩⟩
    simp only [eq,card_singleton,Nat.cast_one,ite_eq_left hu,div_eq_mul_inv,one_mul]
  · have eq : T = ∅ := by
      ext v
      rw [same]
      simp only [notMem_empty,iff_false]
      exact fun ⟨h,e⟩ => hu (e ▸ h)
    simp only [eq,card_empty,Nat.cast_zero,ite_eq_right hu,div_eq_mul_inv,zero_mul]

set_option linter.constructorNameAsVariable false in
theorem fresh_mass (log : Edges) (x u : KeccakState) (fresh : Common.forwardLookup log x = none)
    (room : ∃ w : KeccakState, w ∉ log.map Prod.snd) :
    forwardMass log x u = if u ∈ C (outputs log) then ((C (outputs log)).card : ℝ≥0∞)⁻¹ else 0 := by
  have run : (perm x).run log = (fun u => (u,(x,u)::log)) <$> Common.uniformAvoiding (log.map Prod.snd) := by
    simp only [perm,Common.lazyRandomPermutation,StateT.run,StateT.mk,fresh]
  have law : forwardMass log x u = Pr{let v ← Common.uniformAvoiding (log.map Prod.snd)}[v=u] := by
    change Pr{let z ← (perm x).run log}[z.1=u] = _
    rw [run,prEvent_map]
  have fraction : forwardMass log x u =
      ((univ.filter (fun v : KeccakState => v ∉ log.map Prod.snd ∧ v = u)).card:ℝ≥0∞) / (C (outputs log)).card := by
    refine law.trans ((Common.prEvent_uniformAvoiding room _).trans (same_card_fraction _ _ _ _ ?_ ?_))
    · ext v; simp
    · ext v; simp [B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.available,outputs]
  apply fraction.trans (singleton_fraction _ _ u ?_)
  intro v
  simp only [mem_filter,mem_univ,true_and,inside]

theorem fresh_average (log : Edges) (x : KeccakState) (pay : KeccakState × Edges → ℝ≥0∞)
    (fresh : Common.forwardLookup log x = none) (room : ∃ w : KeccakState, w ∉ log.map Prod.snd) :
    mean ((perm x).run log) pay =
      (∑ u ∈ C (outputs log), pay (u,(x,u)::log)) / (C (outputs log)).card := by
  rw [fresh_mean log x fresh]
  simp_rw [fresh_mass log x _ fresh room,ite_mul,zero_mul]
  rw [sum_ite,filter_mem_eq_inter,univ_inter]
  simp only [sum_const_zero,add_zero,div_eq_mul_inv]
  rw [←Finset.mul_sum,mul_comm]

end AnnexC.IvDistribution
