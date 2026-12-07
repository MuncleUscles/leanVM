import NativeKeccakHeight

/-! Conditional escape probabilities on leanVM's pinned public-coin Keccak verifier.
Every continuation observes the actual transcript. Rejection has zero payoff. -/
namespace AnnexC.LayerSurvival

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open AnnexC.Interactive AnnexC.LayerBound AnnexC.VerifierBound AnnexC.Native
open scoped ENNReal

structure Rate where
  escape : ℝ≥0∞
  survive : ℝ≥0∞
  total : escape + survive = 1

noncomputable def Rate.next (a b : Rate) : Rate where
  escape := a.escape * b.survive + b.escape
  survive := a.survive * b.survive
  total := by
    calc
      _ = (a.escape + a.survive) * b.survive + b.escape := by ring
      _ = 1 := by rw [a.total, one_mul, add_comm, b.total]

noncomputable def counted (n : Nat) (hn : n ≤ Fintype.card E) : Rate where
  escape := errE n
  survive := errE (Fintype.card E - n)
  total := by
    rw [← err_add, Nat.add_sub_of_le hn]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_pos.ne') (by finiteness)

noncomputable def Rate.repeat (r : Rate) : Nat → Rate
  | 0 => ⟨0, 1, zero_add 1⟩
  | n+1 => r.next (r.repeat n)

theorem Rate.repeat_survive (r : Rate) (n : Nat) : (r.repeat n).survive = r.survive ^ n := by
  induction n with
  | zero => simp [Rate.repeat]
  | succ n ih => simp only [Rate.repeat, Rate.next, ih, pow_succ']

theorem Rate.closed (r : Rate) : r.escape = 1 - r.survive := by
  have finite : r.survive ≠ ⊤ := ne_of_lt ((le_add_self.trans_eq r.total).trans_lt ENNReal.one_lt_top)
  rw [← r.total, ENNReal.add_sub_cancel_right finite]

/-- This event also charges malformed returns. A subsequent layer can therefore
use the shape invariant on histories where the discrepancy is still live. -/
def Stage {α : Type} (p : VerifierProgram α) (initial : Prop)
    (shape valid : α → Prop) (r : Rate) : Prop :=
  ∀ (S : Strategy) (h : List Ev), ¬ initial →
    expect S p h (fun a _ => indE (shape a → valid a)) ≤ r.escape

theorem of_budget {α : Type} {p : VerifierProgram α} {A : Prop} {shape valid : α → Prop}
    {n : Nat} (rule : Budget p A shape valid n) (hn : n ≤ Fintype.card E) :
    Stage p A shape valid (counted n hn) := by
  intro S h bad
  exact (rule.change id (fun _ hs => hs) (fun _ hs hv => hv hs)).probability S h bad

private theorem affine {α : Type} (p : VerifierProgram α) (S : Strategy)
    (h : List Ev) (u v : α → List Ev → ℝ≥0∞) (s b : ℝ≥0∞)
    (ub : ∀ a t, u a t ≤ v a t * s + b) :
    expect S p h u ≤ expect S p h v * s + b := by
  induction p generalizing h with
  | ret a => exact ub a h
  | fail => exact zero_le
  | read k ih => exact ih _ _
  | grind n k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [expect, evaluate]
    cases answer h i ps <;> first | exact zero_le | exact ih _ _
  | sample k ih =>
    change avgE _ ≤ avgE _ * s + b
    refine (avgE_mono (fun x => ih x (h ++ [.sample x]))).trans ?_
    have hb := avgE_le_of_le (f := fun _ => b) (c := b) fun _ => le_rfl
    unfold avgE at hb ⊢
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, mul_assoc]
    exact add_le_add le_rfl hb

private theorem one_bound {α : Type} (p : VerifierProgram α) (S : Strategy) (h : List Ev)
    (Q : α → Prop) : expect S p h (fun a _ => indE (Q a)) ≤ 1 := by
  simpa only [zero_mul, add_zero, zero_add, expect_zero] using
    affine p S h (fun a _ => indE (Q a)) (fun _ _ => 0) 0 1
      (fun a _ => by simpa using indE_le_one (Q a))

theorem Stage.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {A : Prop} {shape valid : α → Prop} {out good : β → Prop} {a b : Rate}
    (first : Stage p A shape valid a)
    (rest : ∀ x, shape x → Stage (f x) (valid x) out good b) :
    Stage (p.bind f) A out good (a.next b) := by
  intro S h bad
  rw [expect_bind]
  apply (affine p S h _ (fun x _ => indE (shape x → valid x)) b.survive b.escape ?_).trans
  · exact add_le_add (mul_le_mul_of_nonneg_right (first S h bad) zero_le) le_rfl
  · intro x t
    by_cases escaped : shape x → valid x
    · rw [indE_of escaped, one_mul, add_comm, b.total]
      exact one_bound _ _ _ _
    · rw [indE_of_not escaped, zero_mul, zero_add]
      push Not at escaped
      exact rest x escaped.1 S t escaped.2

/-- A carried proposition may describe an opening against the fixed column.
It stays attached to every one of the twelve actual paired verifier calls. -/
theorem paired (P : Nat) (col : Nat → K) (hn : 2*(P+4)+75 ≤ Fintype.card E) (R : Prop) :
    ∀ (n d : Nat), d+n = 12 → ∀ c : KeccakClaim, ClaimShape P c →
      Stage (keccakLayers (P+4) (List.range' d n) c) (ClaimTrue (statesAt (P+4) col d) P c ∧ R)
        (ClaimShape P) (fun x => ClaimTrue (statesAt (P+4) col 12) P x ∧ R)
        ((counted _ hn).repeat n)
  | 0, d, hd, c, hs => by
    have eq : d = 12 := by omega
    subst d
    intro S h bad
    change indE (ClaimShape P c → _) ≤ 0
    exact (indE_of_not (fun z => bad (z hs))).le
  | n+1, d, hd, c, hs => by
    rw [List.range'_succ, keccakLayers, Rate.repeat]
    apply (of_budget (((layer_budget (statesAt (P+4) col (d+1)) d P c hs).change
      (claimTrue_round (P+4) col (by omega) P c).2 (fun _ h => h) (fun _ _ h => h)).carry R) hn).bind
    exact fun next hnext => paired P col hn R n (d+1) (by omega) next hnext

private theorem Stage.pre {α : Type} {p : VerifierProgram α} {A B : Prop}
    {shape valid : α → Prop} {r : Rate} (stage : Stage p A shape valid r) (ab : A → B) :
    Stage p B shape valid r := fun S h hb => stage S h (fun ha => hb (ab ha))

/-- In challenge order: segment, lanes, committed word, twelve paired layers,
and the two final openings. The scalar read has zero error. -/
noncomputable def verifierRate (P : Nat) (hlayer : 2*(P+4)+75 ≤ Fintype.card E) : Rate :=
  (counted 1 (by rw [card_E]; decide)).next
    ((counted 5 (by rw [card_E]; decide)).next
      ((counted 0 (Nat.zero_le _)).next
        (((counted _ hlayer).repeat 12).next (counted 20 (by rw [card_E]; decide)))))

theorem verifier (P : Nat) (col : Nat → K) (inst output : List E)
    (hi : inst.length = P+4) (ho : output.length = 25) (hlayer : 2*(P+4)+75 ≤ Fintype.card E) :
    Stage (verifyKeccak (P+4) inst output)
      (outClaimsTrueMid (P+4) col inst output ∧ midAgree (P+4) col inst)
      (fun _ => True) (openings (P+4) col) (verifierRate P hlayer) := by
  let h := P+4
  let δ := startDelta h col inst output
  rw [verifyKeccak_eq, gkrProg, keccakSegmentBits_eq]
  unfold verifierRate
  apply (of_budget ((coordinate_budget δ 6 1 [] (by decide)).change
    (claims_of_zeroOn h col inst output) (fun _ hs => hs)
    (fun seg _ (g : ZeroOn δ seg 6) => g)) _).bind
  intro segment hs
  apply (of_budget (coordinate_budget δ 6 5 segment (by rw [hs])) _).bind
  intro lanes hl
  apply (of_budget (budget_read (ZeroOn δ (segment ++ lanes) 6)) _).bind
  intro committed _
  let first := firstClaim inst segment lanes output committed
  have layers := paired P col hlayer (OpenTrue h col inst segment lanes committed)
    12 0 rfl first (firstClaim_shape committed hi hs)
  rw [← List.range_eq_range'] at layers
  apply (layers.pre (fun g => zeroOn_of_first h P rfl col hi hs hl ho committed g.2 g.1)).bind
  intro c hc
  exact of_budget (exclusive_closing_budget P col (input_budget P col) inst output hi segment lanes hs hl
    committed c hc) _

/-- This is the real verifyKeccak with the instance coordinates sampled first.
The event includes all incorrect Keccak padding replays on the fixed candidate. -/
theorem padded (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (hlayer : 2*(P+4)+75 ≤ Fintype.card E) (S : Strategy) (history : List Ev) :
    expect S ((VerifierProgram.sampleChallenges (P+4)).bind (fun inst =>
      verifyKeccak (P+4) inst (reported (P+4) out inst))) history
      (fun r _ => indE (openings (P+4) col r ∧ SignedRounds.badPath (P+4) col out)) ≤
      ((counted (P+4) (by omega)).next (verifierRate P hlayer)).escape := by
  by_cases bad : SignedRounds.badPath (P+4) col out
  · simp only [bad, and_true]
    obtain ⟨msg, path, digest, ok, wrong⟩ := bad
    obtain ⟨δ, initial, catches⟩ := fixed_bad_lane (P+4) col out path ok wrong
    have allStages := (of_budget (coordinate_budget δ (P+4) (P+4) [] (by simp)) (by omega)).bind
      (fun inst hi => (verifier P col inst (reported (P+4) out inst) hi
        (by simp [reported]) hlayer).pre (catches inst hi))
    simpa only [true_implies] using allStages S history initial
  · simp only [bad, and_false, indE_of_not not_false, expect_zero]
    exact zero_le

/-- Single-stage survival over the actual 128-bit binary challenge field. -/
noncomputable def avoid (n : Nat) : ℝ≥0∞ :=
  ((2^128 - n : Nat) : ℝ≥0∞) / (2 : ℝ≥0∞)^128

theorem counted_survival (n : Nat) (hn : n ≤ Fintype.card E) :
    (counted n hn).survive = avoid n := by
  simp only [counted, errE, card_E, avoid, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]

theorem padded_bound (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (hlayer : 2*(P+4)+75 ≤ Fintype.card E) (S : Strategy) (history : List Ev) :
    expect S ((VerifierProgram.sampleChallenges (P+4)).bind (fun inst =>
      verifyKeccak (P+4) inst (reported (P+4) out inst))) history
      (fun r _ => indE (openings (P+4) col r ∧ SignedRounds.badPath (P+4) col out)) ≤
      1 - avoid (P+4) * (avoid 1 * (avoid 5 * (avoid (2*(P+4)+75)^12 * avoid 20))) := by
  have zeroCount : (counted 0 (Nat.zero_le _)).survive = 1 := by
    simpa only [counted, errE, Nat.cast_zero, zero_mul, zero_add] using
      (counted 0 (Nat.zero_le _)).total
  have b := padded P col out hlayer S history
  rw [Rate.closed] at b
  simpa only [verifierRate, Rate.next, Rate.repeat_survive, zeroCount, one_mul, counted_survival] using b

/-- Every header accepted by the pinned announcement reader specializes the
product to its actual Keccak height, including the native packed layer size. -/
theorem after_header (prog : LeanIsaProgram) {l : List Ev} {a : Verifier.Layout × Nat}
    (header : (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret a))
    (col : Nat → K) (out : Nat → KeccakState) (S : Strategy) (history : List Ev) :
    ∃ s : Sizes, a.1 = verifierLayout prog s ∧ 9 ≤ s.τ 5 ∧ s.τ 5 ≤ 23 ∧
      expect S ((VerifierProgram.sampleChallenges (s.τ 5)).bind (fun inst =>
        verifyKeccak (s.τ 5) inst (reported (s.τ 5) out inst))) history
        (fun r _ => indE (openings (s.τ 5) col r ∧ SignedRounds.badPath (s.τ 5) col out)) ≤
        1 - avoid (s.τ 5) * (avoid 1 * (avoid 5 * (avoid (2*s.τ 5+75)^12 * avoid 20))) := by
  obtain ⟨s, ha, _, lay, _⟩ := readSizes_ret_sizes prog header
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  refine ⟨s, lay, lo, hi, ?_⟩
  have bound := padded_bound (s.τ 5 - 4) col out (by rw [card_E]; omega) S history
  rwa [Nat.sub_add_cancel (by omega : 4 ≤ s.τ 5)] at bound

end AnnexC.LayerSurvival
