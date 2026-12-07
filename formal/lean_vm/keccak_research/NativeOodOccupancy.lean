import NativeRowCommitment
import SubmittedOccupancy
import LeanVM.Protocol.ToArkLib.Whir.Ood
import CompPoly.Multilinear.Unique

namespace AnnexC.NativeOodOccupancy

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.CommitmentSelection
open scoped ENNReal

private theorem expect_sum {α A : Type} (p : VerifierProgram α) (S : Strategy)
    (h : List Ev) (T : Finset A) (f : A → α → List Ev → ℝ≥0∞) :
    expect S p h (fun x t => ∑ a ∈ T, f a x t) = ∑ a ∈ T, expect S p h (f a) := by
  induction p generalizing h with
  | ret x => rfl
  | fail => simp [expect,evaluate]
  | read k ih => exact ih _ _
  | grind n k ih => exact ih _
  | commit ht w k ih => exact ih _
  | sample k ih =>
    change avgE (fun c => expect S (k c) (h++[.sample c]) _) =
      ∑ a ∈ T, avgE (fun c => expect S (k c) (h++[.sample c]) (f a))
    simp only [ih,avgE,Finset.mul_sum]
    rw [Finset.sum_comm]
  | query i ps k ih =>
    simp only [expect,evaluate]
    cases ans : answer h i ps with
    | none => simp
    | some rows => exact ih _ _

/-- Only candidates that meet the returned OOD scalar can contribute. Their later
failures may be correlated. The expectation bound is conditional on the entire history. -/
theorem stages_fiber (prog : LeanIsaProgram) (s : Sizes) (P rate : Nat)
    (bus : BusResult) (hf : opKeccak < bus.forms.length) (input : Digest256)
    (T : Finset (Column (verifierLayout prog s).stackLog)) (z : List E) (y : E)
    (S : Strategy) (h : List Ev) (cost : ℝ≥0∞) (bound : FixedBound prog s P rate input cost) :
    expect S (stages (verifierLayout prog s) rate (oodClaim z y) bus input) h (fun r _ => indE
      (∃ q ∈ T, allHold q r.2 ∧ ¬ PublicStatement.holds (P+4)
          (qkOf (verifierLayout prog s) q) r.1.1 r.1.2)) ≤
      ((T.filter (fun q => stackAt q z = y)).card : ℝ≥0∞) * cost := by
  classical
  let layout := verifierLayout prog s
  let p := stages layout rate (oodClaim z y) bus input
  let U := T.filter (fun q => stackAt q z = y)
  let f := fun (q : Column layout.stackLog) (r : StackObservation) (_ : List Ev) =>
    indE (allHold q r.2 ∧ ¬ PublicStatement.holds (P+4) (qkOf layout q) r.1.1 r.1.2)
  calc
    _ ≤ expect S p h (fun r t => ∑ q ∈ U, f q r t) := by
      apply le_of_le_of_eq (expect_shift p S h _ _ 0 ?_) (add_zero _)
      intro l r hr t
      rw [add_zero]
      by_cases existsBad : ∃ q ∈ T, allHold q r.2 ∧ ¬ PublicStatement.holds (P+4)
            (qkOf layout q) r.1.1 r.1.2
      · rw [indE_of existsBad]
        obtain ⟨q,hq,hold,wrong⟩ := existsBad
        have answer := hold _ (returned_ood _ _ _ _ _ hr)
        have inU : q ∈ U := Finset.mem_filter.mpr ⟨hq,answer⟩
        exact (show 1 ≤ f q r t by rw [show f q r t = 1 from indE_of ⟨hold,wrong⟩]).trans
          (Finset.single_le_sum (f := fun a => f a r t) (fun _ _ => zero_le) inU)
      · rw [indE_of_not existsBad]; exact zero_le
    _ = ∑ q ∈ U, expect S p h (f q) := expect_sum _ _ _ _ _
    _ ≤ ∑ _q ∈ U, cost := Finset.sum_le_sum fun q _ => bound q _ _ hf _ _
    _ = _ := by simp [U]

private def values {μ : Nat} (q : Column μ) (i : Fin (2^μ)) : E := (tableE q)[i]

private theorem native_table {μ : Nat} (q : Column μ) (f : Fin μ → E) :
    stackAt q (List.ofFn f) = MvPolynomial.eval f (B_024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b.AnnexC.OodOccupancy.tablePoly (values q)) := by
  rw [←Vector.toList_ofFn,stackAt_eq_evalMle]
  simp [B_024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b.AnnexC.OodOccupancy.tablePoly, values, CompPoly.CMlPolynomialEval.eval_mle_eq_eval,
    CompPoly.CMlPolynomialEval.eval, Vector.dotProduct_eq_root_dotProduct, dotProduct, apply_ite,
    CompPoly.CMlPolynomialEval.lagrangeBasis, Vector.get_eq_getElem]

private noncomputable def count {μ : Nat} (T : Finset (Column μ)) (z : List E) (y : E) : Nat :=
  (T.filter fun q => stackAt q z = y).card

private noncomputable def maxReply {μ : Nat} (T : Finset (Column μ)) (z : List E) : E :=
  Classical.choose (Finset.exists_max_image Finset.univ (count T z) Finset.univ_nonempty)

private theorem le_max {μ : Nat} (T : Finset (Column μ)) (z : List E) (y : E) :
    count T z y ≤ count T z (maxReply T z) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (count T z) Finset.univ_nonempty)).2
    y (Finset.mem_univ _)

private theorem sum_fibers {μ : Nat} (T : Finset (Column μ)) (L : Nat) (size : T.card ≤ L)
    (ht : 0 < μ) :
    ∑ f : Fin μ → E, count T (List.ofFn f) (maxReply T (List.ofFn f)) ≤
      Fintype.card E ^ μ + L.choose 2 * (μ * Fintype.card E ^ (μ-1)) := by
  have inj : Set.InjOn (values (μ := μ)) T := by
    intro a _ b _ eq
    apply tableE_injective
    exact Vector.ext fun i hi => congrFun eq ⟨i,hi⟩
  have core := B_024797d4305b4c6f81e1e5a59a89eab93aeec9bc170f1f6c2840a53f4e2e0d2b.AnnexC.OodOccupancy.adaptive_opening T values inj ht (fun f => maxReply T (List.ofFn f))
  refine le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.choose_le_choose 2 size)) _)
  simpa only [count, native_table] using core

/-- Average the multiplicity across the actual native challenge instructions. -/
private theorem average (μ L : Nat) (height : μ ≠ 0) (T : Finset (Column μ)) (size : T.card ≤ L)
    (b : ℝ≥0∞) (S : Strategy) (h : List Ev) :
    expect S (sampleChallenges μ) h (fun z _ =>
      (count T z (maxReply T z) : ℝ≥0∞) * b) ≤
      (1 + oodError L μ) * b := by
  let c := fun z : List E => count T z (maxReply T z)
  let G := fun z : List E => (c z : ℝ≥0∞)*b
  have equ := samples_expect (samplesOnly_sampleN μ) S (fun z _ => G z) h []
  rw [List.append_nil,Whir.Sound.retExp_sampleN] at equ
  change expect S (sampleChallenges μ) h (fun z _ => G z) ≤ _
  rw [equ]
  obtain ⟨k,rfl⟩ : ∃ k, μ = k+1 := ⟨μ-1, by omega⟩
  let Q : ℝ≥0∞ := Fintype.card E
  have cancel : Q⁻¹ * Q = 1 := ENNReal.inv_mul_cancel (by simp [Q]) (ENNReal.natCast_ne_top _)
  have fcancel (n : Nat) : Q⁻¹^n * Q^n = 1 := by rw [←mul_pow,cancel,one_pow]
  have sumCap : (∑ f : Fin (k+1) → E, (c (List.ofFn f) : ℝ≥0∞)) ≤
      Q^(k+1) + (L.choose 2 : ℝ≥0∞) * ((k+1 : Nat) * Q^k) := by
    rw [←Nat.cast_sum]
    dsimp only [c,Q]
    exact_mod_cast (show _ ≤ Fintype.card E^(k+1) + L.choose 2 * ((k+1) * Fintype.card E ^ k) by
      simpa only [Nat.add_sub_cancel] using sum_fibers T L size (Nat.zero_lt_succ k))
  change Q⁻¹^(k+1) * (∑ f : Fin (k+1) → E, (c (List.ofFn f) : ℝ≥0∞)*b) ≤ _
  rw [←Finset.sum_mul,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ zero_le
  calc
    _ ≤ Q⁻¹^(k+1) * (Q^(k+1) + (L.choose 2 : ℝ≥0∞) * ((k+1 : Nat) * Q^k)) :=
      mul_le_mul_of_nonneg_left sumCap zero_le
    _ = 1 + oodError L (k+1) := by
      rw [mul_add,fcancel,oodError,div_eq_mul_inv,Nat.cast_mul]
      congr 1
      calc
        _ = ((L.choose 2 : ℝ≥0∞) * ((k+1 : Nat) : ℝ≥0∞) * Q⁻¹) * (Q⁻¹^k * Q^k) := by ring
        _ = _ := by rw [fcancel,mul_one]

set_option maxHeartbeats 900000 in
theorem after_commit (prog : LeanIsaProgram) (s : Sizes) (P : Nat)
    (rate : Nat) (check : List K → List E → E → VerifierProgram Unit) (input : Digest256)
    (cands : Set (Column (verifierLayout prog s).stackLog)) (finite : cands.Finite)
    (L : Nat) (card : cands.ncard ≤ L) (height : (verifierLayout prog s).stackLog ≠ 0)
    (S : Strategy) (h : List Ev) (b : ℝ≥0∞) (bound : FixedBound prog s P rate input b) :
    expect S (afterCommit check (verifierLayout prog s) rate input) h (fun r _ => indE
      (∃ q ∈ cands, allHold q r.2 ∧ ¬ PublicStatement.holds (P+4)
          (qkOf (verifierLayout prog s) q) r.1.1 r.1.2)) ≤
      (1 + oodError L (verifierLayout prog s).stackLog) * b := by
  classical
  let layout := verifierLayout prog s
  let μ := layout.stackLog
  let T := finite.toFinset
  let h₀ := h++[.grind Whir.oodGrindingBits]
  let envelope := fun z : List E => (count T z (maxReply T z) : ℝ≥0∞) * b
  have size : T.card ≤ L := by rwa [←Set.ncard_eq_toFinset_card cands finite]
  simp only [afterCommit,Front.readOod_eq,VerifierProgram.bind_eq,expect_bind]
  change expect S (sampleChallenges μ) h₀ _ ≤ _
  refine le_trans ?_ (average μ L height T size b S h₀)
  apply le_of_le_of_eq (expect_shift _ _ _ _ (fun z _ => envelope z) 0 ?_) (add_zero _)
  intro _ z _ hist
  rw [add_zero]
  change expect S (verifyBusBalance check layout) _ _ ≤ envelope z
  apply TablePoint.bus_forms
  intro bus fresh hf
  let y := S.msg hist
  have single := stages_fiber prog s P rate bus hf input T z y S fresh b bound
  have cnt := le_max T z y
  have multi : ((T.filter (fun q => stackAt q z = y)).card : ℝ≥0∞) * b ≤ envelope z := by
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast cnt
  simpa only [T,Set.Finite.mem_toFinset] using single.trans multi

end AnnexC.NativeOodOccupancy
