module

public import SignedVerifier

/-! The two soundness equations of the pinned Annex C, with output-lane
evaluations supplied at the sampled point and the middle column fixed before it. -/

@[expose] public section
namespace AnnexC.PublicStatement

open AnnexC.Interactive AnnexC.VerifierBound AnnexC.Native
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open scoped ENNReal

/-- The output equation at the actual point and the chaining equation at every Boolean row. -/
def holds (h : Nat) (col : Nat → K) (pt ys : List E) : Prop :=
  outClaimsTrue h col pt ys ∧ RegionValid h col

private theorem output_of_chain {h : Nat} {col : Nat → K} (chain : RegionValid h col)
    {pt ys : List E} (claims : outClaimsTrueMid h col pt ys) : outClaimsTrue h col pt ys := by
  intro l hl
  refine Eq.trans ?_ (claims l hl)
  apply Finset.sum_congr rfl
  intro x hx
  have join : roundsFrom 12 12 (roundsFrom 0 12 (inState h col 0 x)) =
      keccakF1600 (inState h col 0 x) := by
    unfold roundsFrom keccakF1600
    rw [← List.foldl_append]
    rfl
  dsimp only
  rw [chain x (Finset.mem_range.mp hx), join]

private theorem middle_of_lanes (h : Nat) (col : Nat → K) (x : Nat) (a : KeccakState)
    (same : ∀ l : Fin 25, laneWord a l = col (x + 2^h*(25+l))) : inState h col 1 x = a := by
  apply Vector.ext
  intro i hi
  have cell := lane_inState h col 1 x hi
  simp only [Nat.mul_one] at cell
  rw [← same ⟨i,hi⟩] at cell
  exact ((lane_eq _ hi).symm.trans cell).trans (lane_eq a hi)

/-- A false middle column has a fixed discrepant lane before the instance point is sampled. -/
private theorem middle_discrepancy {h : Nat} {col : Nat → K} (bad : ¬ RegionValid h col) :
    ∃ δ : Nat → E, ¬ ZeroOn δ [] h ∧
      ∀ pt : List E, pt.length = h → midAgree h col pt → ZeroOn δ pt h := by
  classical
  have mismatch : ∃ (x : Fin (2^h)) (l : Fin 25),
      laneWord (roundsFrom 0 12 (inState h col 0 x)) l ≠ col (x + 2^h*(25+l)) := by
    by_contra! same
    apply bad
    intro x hx
    exact middle_of_lanes h col x _ (same ⟨x,hx⟩)
  obtain ⟨x,l,ne⟩ := mismatch
  let f := fun i => laneWord (roundsFrom 0 12 (inState h col 0 i)) l
  let g := fun i => col (i + 2^h*(25+l))
  refine ⟨fun i => ofK (f i) - ofK (g i), ?_, ?_⟩
  · intro hz
    exact ne (ofK_injective (sub_eq_zero.mp ((zeroOn_nil _ _).mp hz x x.isLt)))
  · intro pt hp agrees
    apply (zeroOn_full _ hp).mpr
    simpa only [mul_sub, Finset.sum_sub_distrib, stepMle, f, g] using
      sub_eq_zero.mpr (agrees l l.isLt)

/-- Return the sampled instance point with the opening claims, so the final
event can refer to the public statement at that very point. -/
noncomputable def withPoint (h : Nat) (run : List E → VerifierProgram Result) :
    VerifierProgram (List E × Result) :=
  (VerifierProgram.sampleChallenges h).bind fun pt => (run pt).bind fun r => .ret (pt,r)

/-- A fixed discrepant lane suffices even for transcript-dependent output claims. -/
theorem statement_discrepancy (h : Nat) (col : Nat → K) : ∃ δ : Nat → E, ¬ ZeroOn δ [] h ∧ ∀ pt ys : List E, pt.length = h →
    ((outClaimsTrueMid h col pt ys ∧ midAgree h col pt) ∧ ¬ holds h col pt ys) →
      ZeroOn δ pt h := by
  by_cases chain : RegionValid h col
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro hz
      exact one_ne_zero ((zeroOn_nil _ _).mp hz 0 (by positivity))
    · intro pt ys _ hp
      exact (hp.2 ⟨output_of_chain chain hp.1.1,chain⟩).elim
  · obtain ⟨δ,hn,atPoint⟩ := middle_discrepancy chain
    exact ⟨δ,hn,fun pt _ len hp => atPoint pt len hp.1.2⟩

private theorem statement_probability (P : Nat) (col : Nat → K) (ys : List E → List E)
    (run : List E → VerifierProgram Result)
    (base : ∀ pt, pt.length = P+4 → Budget (run pt)
      (outClaimsTrueMid (P+4) col pt (ys pt) ∧ midAgree (P+4) col pt)
      (fun _ => True) (openings (P+4) col) (24*(P+4)+938))
    (S : Strategy) (history : List Ev) :
    expect S (withPoint (P+4) run) history
      (fun z _ => indE (openings (P+4) col z.2 ∧ ¬ holds (P+4) col z.1 (ys z.1))) ≤
        (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  let h := P+4
  obtain ⟨δ,hn,atPoint⟩ := statement_discrepancy h col
  let valid := fun z : List E × Result => openings h col z.2 ∧ ¬ holds h col z.1 (ys z.1)
  have b : Budget (withPoint h run) (ZeroOn δ [] h) (fun _ => True) valid
      (h + (24*h+938+0)) := by
    apply (coordinate_budget δ h h [] (by simp)).bind
    intro pt hp
    have tail := (base pt hp).carry (¬ holds h col pt (ys pt))
    apply (tail.change (atPoint pt (ys pt) hp) (fun _ t => t) (fun _ _ g => g)).bind
    intro r _
    exact budget_ret (pt,r) (fun _ => True) valid trivial id
  have result := b.probability S history hn
  rw [show h + (24*h+938+0) = 25*h+938 by omega] at result
  simpa only [h, valid, errE, card_E, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
    div_eq_mul_inv] using result

/-- Annex C's fixed-commitment interactive soundness for arbitrary public
lane claims at the sampled point, before ring switching and PCS. -/
theorem native_equations (P : Nat) (col : Nat → K) (ys : List E → List E)
    (width : ∀ pt, pt.length = P+4 → (ys pt).length = 25) (S : Strategy) (history : List Ev) :
    expect S (withPoint (P+4) (fun pt => verifyKeccak (P+4) pt (ys pt))) history
      (fun z _ => indE (openings (P+4) col z.2 ∧ ¬ holds (P+4) col z.1 (ys z.1))) ≤
        (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 :=
  statement_probability P col ys _ (fun pt hp => verifier_budget P col pt (ys pt) hp (width pt hp))
    S history

open AnnexC.PackedEvaluation AnnexC.SignedVerifier

/-- The same two equations with arbitrary quintic public words and private
reads. The checked verifier enforces signed-bit constraints before use. -/
theorem wire_equations (P : Nat) (col : Nat → K) (ys : List E → List Wires)
    (width : ∀ pt, pt.length = P+4 → (ys pt).length = 25) (W : WireProver) (history : List Ev) :
    rawExpect W (fun z : List E × Result => fun _ =>
      indE (openings (P+4) col z.2 ∧ ¬ holds (P+4) col z.1 ((ys z.1).map decode)))
      (withPoint (P+4) (fun pt => checkedVerifier P pt (ys pt))) history ≤
        (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  refine (raw_le W _ _ _).trans (statement_probability P col (fun pt => (ys pt).map decode)
    _ ?_ W.decoded history)
  intro pt hp
  rw [checkedVerifier_eq]
  split
  · exact verifier_budget P col pt _ hp (by simpa only [List.length_map] using width pt hp)
  · intro S hist pay b cap _ _
    exact ⟨zero_le,fun _ => zero_le⟩

end AnnexC.PublicStatement
