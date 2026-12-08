import OccupancyCommitment
import Common.Sponge
import Common.Lanes
import LeanVM.Protocol.Compile.Rom.Encoding

/-! Fresh forward outputs for the actual permutation used by leanVM's OOD grind.
The log contains previously fixed answers in either direction. -/
namespace AnnexC.FreshOod
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

abbrev Edges := Common.PermutationEdges KeccakState

variable {W : Type} [Fintype W] [DecidableEq W] [SampleableType W]

noncomputable def forwardMass (log : Common.PermutationEdges W) (x u : W) : ℝ≥0∞ :=
  Pr{let z ← (Common.lazyRandomPermutation (.forward x)).run log}[z.1 = u]

noncomputable def population (W : Type) [Fintype W] := Fintype.card W

noncomputable def correction (W : Type) [Fintype W] (h : Nat) : ℝ≥0∞ :=
  (population W : ℝ≥0∞) / ((population W-h : Nat) : ℝ≥0∞)

omit [SampleableType W] in
private theorem remaining (log : Common.PermutationEdges W) :
    (Finset.univ.filter (fun u : W => u ∉ log.map Prod.snd)).card =
      population W - (log.map Prod.snd).toFinset.card := by
  classical
  have eq : (Finset.univ.filter (fun u : W => u ∉ log.map Prod.snd)) =
      Finset.univ \ (log.map Prod.snd).toFinset := by ext u; simp
  rw [eq,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,population]

omit [SampleableType W] in
private theorem separation (log : Common.PermutationEdges W) {h : Nat} (hlen : log.length ≤ h) :
    population W-h ≤ (Finset.univ.filter (fun u : W => u ∉ log.map Prod.snd)).card := by
  rw [remaining]
  apply Nat.sub_le_sub_left
  exact ((List.toFinset_card_le _).trans_eq (List.length_map ..)).trans hlen

theorem point_mass (log : Common.PermutationEdges W) (x u : W) {h : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length ≤ h) (room : h < population W) :
    forwardMass log x u ≤ (((population W-h : Nat) : ℝ≥0∞))⁻¹ := by
  classical
  let T := Finset.univ.filter (fun z : W => z ∉ log.map Prod.snd)
  have size := separation log hlen
  have pos : 0 < T.card := lt_of_lt_of_le (Nat.sub_pos_of_lt room) size
  have ex : ∃ a : W, a ∉ log.map Prod.snd := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
    exact ⟨a,(Finset.mem_filter.mp ha).2⟩
  have dist : forwardMass log x u = Pr{let y ← Common.uniformAvoiding (log.map Prod.snd)}[y = u] := by
    unfold forwardMass
    change Pr{let z ← (match Common.forwardLookup log x with
      | some y => pure (y,log)
      | none => (fun y => (y,(x,y)::log)) <$> Common.uniformAvoiding (log.map Prod.snd))}[z.1 = u] = _
    rw [fresh,prEvent_map]
  rw [dist, Common.prEvent_uniformAvoiding ex]
  have atMost : (Finset.univ.filter (fun v : W => v ∉ log.map Prod.snd ∧ v = u)).card ≤ 1 := by
    apply le_trans (Finset.card_le_card (t := {u}) ?_) (Finset.card_singleton u).le
    intro v hv; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hv).2.2
  rw [div_eq_mul_inv]
  calc
    _ ≤ 1 * ((T.card : ℝ≥0∞))⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast atMost) zero_le
    _ ≤ _ := by rw [one_mul]; exact ENNReal.inv_le_inv.mpr (by exact_mod_cast size)

theorem dominated (log : Common.PermutationEdges W) (x : W) {h : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length ≤ h) (room : h < population W)
    (f : W → ℝ≥0∞) :
    ∑ u, forwardMass log x u * f u ≤ correction W h * ((∑ u, f u) / Fintype.card W) := by
  let n : ℝ≥0∞ := population W
  let k : ℝ≥0∞ := (population W-h : Nat)
  have hn : n ≠ 0 := by
    change ((population W : Nat) : ℝ≥0∞) ≠ 0
    exact_mod_cast Nat.ne_of_gt (Nat.zero_lt_of_lt room)
  have cancel : n * n⁻¹ = 1 := ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _)
  calc
    _ ≤ ∑ u, k⁻¹ * f u := Finset.sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_right (point_mass log x u fresh hlen room) zero_le
    _ = k⁻¹ * (∑ u, f u) := (Finset.mul_sum ..).symm
    _ = (n*k⁻¹) * ((∑ u, f u)*n⁻¹) := by
      calc
        _ = (n*n⁻¹) * (k⁻¹ * (∑ u, f u)) := by rw [cancel,one_mul]
        _ = _ := by ac_rfl
    _ = _ := by simp only [correction,div_eq_mul_inv,n,k,population]

theorem fresh_grind (log : Edges) (x : KeccakState) {h bits : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length ≤ h) (room : h < population KeccakState)
    (width : bits ≤ 64) (pay : E → ℝ≥0∞) :
    ∑ u, forwardMass log x u * (Rom.ind (powOk bits (Keccak.lane u 2) = true) * pay (challengeOf u)) ≤
      correction KeccakState h * ((2 : ℝ≥0∞)⁻¹ ^ bits * avgE pay) := by
  refine (dominated log x fresh hlen room _).trans_eq ?_
  rw [Rom.sum_powOk_mul_challengeOf_div,Rom.sum_powOk_lane_div_eq width]
  simp only [avgE,ENNReal.div_eq_inv_mul]

theorem fresh_challenge (log : Edges) (x : KeccakState) {h : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length ≤ h) (room : h < population KeccakState)
    (pay : E → ℝ≥0∞) :
    ∑ u, forwardMass log x u * pay (challengeOf u) ≤ correction KeccakState h * avgE pay := by
  refine (dominated log x fresh hlen room _).trans_eq ?_
  rw [Rom.sum_challengeOf_div]
  simp only [avgE,ENNReal.div_eq_inv_mul]

end AnnexC.FreshOod
