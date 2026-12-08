import NativeIvFreshMass
namespace AnnexC.IvDistribution
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.HeaderRisk
open OracleComp OracleSpec MeasureTheory Finset
open scoped ENNReal
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
local notation "R" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.firstRepeat
local notation "V" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.available
local notation "Skey" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.seed
local notation "Akey" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.absorbInput
noncomputable def liftQ (q : ℚ) : ℝ≥0∞ := ENNReal.ofReal (q:ℝ)

theorem lift_average {A : Type} (s : Finset A) (f : A → ℚ) (hf : ∀ a ∈ s, 0 ≤ f a) (pos : 0 < s.card) :
    (∑ a ∈ s, liftQ (f a)) / s.card = liftQ ((∑ a ∈ s, f a) / s.card) := by
  unfold liftQ
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,ENNReal.ofReal_div_of_pos (by exact_mod_cast pos),
      ENNReal.ofReal_natCast,ENNReal.ofReal_sum_of_nonneg (fun a ha => by exact_mod_cast hf a ha)]

theorem repeat_nonneg (d : Digest256) (bs : List (List UInt8)) (x : KeccakState) (keys used : Finset KeccakState) :
    0 ≤ R d bs x keys used := by
  induction bs generalizing x keys used with
  | nil => unfold B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.firstRepeat; positivity
  | cons b bs ih =>
    unfold B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.firstRepeat
    refine div_nonneg (sum_nonneg (fun u _ => ?_)) (by positivity)
    split
    · norm_num
    · apply ih

private theorem ins_cons (x u : KeccakState) (log : Edges) :
    inputs ((x,u)::log) = insert x (inputs log) := by simp [inputs]
private theorem outs_cons (x u : KeccakState) (log : Edges) :
    outputs ((x,u)::log) = insert u (outputs log) := by simp [outputs]
private theorem seed_eq (u : KeccakState) (d : Digest256) : Skey d u = seedInput (digestOf u) d := rfl
private theorem block_eq (b : List UInt8) (u : KeccakState) : Akey b u = absorbInput b u := rfl

private theorem seed_hit (log : Edges) (x u : KeccakState) (d : Digest256) :
    Common.forwardLookup ((x,u)::log) (seedInput (digestOf u) d) ≠ none ↔
      Skey d u ∈ insert x (inputs log) := by
  rw [hit_iff,ins_cons,seed_eq]

private theorem mem_available (log : Edges) (u : KeccakState) : u ∈ V (outputs log) ↔ u ∉ log.map Prod.snd := by
  simp [B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.available,outputs]

private theorem unused {A : Type} (s : Finset A) (l : List A) (pos : 0 < s.card)
    (mem : ∀ a, a ∈ s ↔ a ∉ l) : ∃ a : A, a ∉ l := by
  obtain ⟨a,ha⟩ := card_pos.mp pos
  exact ⟨a,(mem a).mp ha⟩

private theorem room_info (log : Edges) (n : Nat) (room : log.length+n < 2^1600) :
    0 < (V (outputs log)).card ∧ ∃ w : KeccakState, w ∉ log.map Prod.snd := by
  have count : (outputs log).card ≤ log.length :=
    (List.toFinset_card_le _).trans_eq (List.length_map ..)
  have size : 0 < (V (outputs log)).card := by
    rw [B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.available_card]
    omega
  exact ⟨size,unused _ _ size (mem_available log)⟩

set_option linter.constructorNameAsVariable false in
theorem walk_transfer (d : Digest256) (bs : List (List UInt8)) (x : KeccakState) (log : Edges)
    (fresh : Common.forwardLookup log x = none) (room : log.length+bs.length < 2^1600) :
    mean ((walk (bs.map absorbInput) x).run log) (fun p => Rom.ind (Common.forwardLookup p.2 (seedInput (digestOf p.1) d) ≠ none)) ≤
      liftQ (R d bs x (inputs log) (outputs log)) := by
  induction bs generalizing x log with
  | nil =>
    obtain ⟨size,ex⟩ := room_info _ _ room
    rw [List.map_nil,walk,fresh_average log x _ fresh ex]
    have eq (u : KeccakState) :
        Rom.ind (Common.forwardLookup ((x,u)::log) (seedInput (digestOf u) d) ≠ none) =
          (if Skey d u ∈ insert x (inputs log) then (1:ℝ≥0∞) else 0) := by
      unfold Rom.ind
      simp only [seed_hit]
    simp_rw [eq]
    rw [Finset.sum_boole]
    change _ ≤ liftQ (_ / _)
    unfold liftQ
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,ENNReal.ofReal_div_of_pos (by exact_mod_cast size),
      ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]
  | cons b bs ih =>
    obtain ⟨size,ex⟩ := room_info _ _ room
    let f := fun (p : KeccakState × Edges) => Rom.ind (Common.forwardLookup p.2 (seedInput (digestOf p.1) d) ≠ none)
    let k := insert x (inputs log)
    let future := fun u => if Akey b u ∈ k then (1:ℚ) else R d bs (Akey b u) k (insert u (outputs log))
    have nonneg (u : KeccakState) : 0 ≤ future u := by
      dsimp [future]
      split
      · exact zero_le_one
      · exact repeat_nonneg ..
    rw [List.map_cons,walk,StateT.run_bind]
    change mean (((perm x).run log) >>= _) f ≤ _
    rw [mean_seq,fresh_average log x _ fresh ex]
    change _ ≤ liftQ ((∑ u ∈ V (outputs log), future u) / (V (outputs log)).card)
    rw [←lift_average _ future (fun u _ => nonneg u) size]
    apply ENNReal.div_le_div_right (sum_le_sum (fun u _ => ?_))
    change mean ((walk (bs.map absorbInput) (absorbInput b u)).run ((x,u)::log)) f ≤ liftQ (future u)
    by_cases h : Akey b u ∈ k
    · simp only [future,ite_eq_left h,liftQ,Rat.cast_one,ENNReal.ofReal_one]
      exact mean_cap _ f 1 fun p => Rom.ind_le_one _
    · simp only [future,ite_eq_right h]
      have miss : Common.forwardLookup ((x,u)::log) (absorbInput b u) = none := by
        by_contra no
        apply h
        rw [block_eq]
        simpa only [k,ins_cons] using (hit_iff _ _).mp no
      have enough : ((x,u)::log).length + bs.length < 2^1600 := by
        simp only [List.length_cons] at room ⊢
        omega
      simpa only [k,block_eq,ins_cons,outs_cons] using ih (absorbInput b u) ((x,u)::log) miss enough
end AnnexC.IvDistribution
