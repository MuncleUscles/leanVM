import NativeRowComposition
import NativeAdaptiveSurvival

/-! Composition through all twelve paired layers of the pinned verifier. As in the
original fixed-column theorem the event requires honest final openings. -/
namespace AnnexC.RowComposition

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open AnnexC.Interactive AnnexC.LayerSurvival AnnexC.LayerBound AnnexC.VerifierBound
open AnnexC.OpeningReduction AnnexC.Native
open AnnexC.AdaptiveSurvival (instanceRate)
open scoped ENNReal

/-- All twelve paired layer calls with a single fixed opening condition. -/
theorem paired (P : Nat) (col : Nat → K) (R : Prop) :
    ∀ (n d : Nat), d+n = 12 → ∀ c : KeccakClaim, ClaimShape P c →
      Stage (keccakLayers (P+4) (List.range' d n) c) (ClaimTrue (statesAt (P+4) col d) P c ∧ R)
        (ClaimShape P) (fun x => ClaimTrue (statesAt (P+4) col 12) P x ∧ R)
        ((layerRate P).repeat n)
  | 0, d, hd, c, hs => by
    have eq : d = 12 := by omega
    subst d
    intro S h bad
    change indE (ClaimShape P c → _) ≤ 0
    exact (indE_of_not (fun z => bad (z hs))).le
  | n+1, d, hd, c, hs => by
    rw [List.range'_succ, keccakLayers, Rate.repeat]
    have first := layer (statesAt (P+4) col (d+1)) d P c hs R
    refine Stage.bind (a := layerRate P) (shape := ClaimShape P)
      (valid := fun x => ClaimTrue (statesAt (P+4) col (d+1)) P x ∧ R) ?_ ?_
    · intro S h bad
      exact first S h (fun g => bad ⟨(claimTrue_round (P+4) col (by omega) P c).2 g.1,g.2⟩)
    · exact fun next hnext => paired P col R n (d+1) (by omega) next hnext


private theorem pre {α : Type} {p : VerifierProgram α} {A B : Prop}
    {shape valid : α → Prop} {r : Rate} (stage : Stage p A shape valid r) (ab : A → B) :
    Stage p B shape valid r := fun S h hb => stage S h (fun ha => hb (ab ha))

/-- In challenge order: segment, lanes, committed word, twelve paired layers,
and the two final openings. The scalar read has zero error. -/
noncomputable def rowVerifierRate (P : Nat) : Rate :=
  (counted 1 (by rw [card_E]; decide)).next
    ((counted 5 (by rw [card_E]; decide)).next
      ((counted 0 (Nat.zero_le _)).next
        (((layerRate P).repeat 12).next (counted 20 (by rw [card_E]; decide)))))

theorem native_verifier (P : Nat) (col : Nat → K) (inst output : List E)
    (hi : inst.length = P+4) (ho : output.length = 25) :
    Stage (verifyKeccak (P+4) inst output)
      (outClaimsTrueMid (P+4) col inst output ∧ midAgree (P+4) col inst)
      (fun _ => True) (openings (P+4) col) (rowVerifierRate P) := by
  let h := P+4
  let δ := startDelta h col inst output
  rw [verifyKeccak_eq, gkrProg, keccakSegmentBits_eq]
  unfold rowVerifierRate
  apply (of_budget ((coordinate_budget δ 6 1 [] (by decide)).change
    (claims_of_zeroOn h col inst output) (fun _ hs => hs)
    (fun seg _ (g : ZeroOn δ seg 6) => g)) _).bind
  intro segment hs
  apply (of_budget (coordinate_budget δ 6 5 segment (by rw [hs])) _).bind
  intro lanes hl
  apply (of_budget (budget_read (ZeroOn δ (segment ++ lanes) 6)) _).bind
  intro committed _
  let first := firstClaim inst segment lanes output committed
  have layers := paired P col (OpenTrue h col inst segment lanes committed)
    12 0 rfl first (firstClaim_shape committed hi hs)
  rw [← List.range_eq_range'] at layers
  apply (pre layers (fun g => zeroOn_of_first h P rfl col hi hs hl ho committed g.2 g.1)).bind
  intro c hc
  exact of_budget (exclusive_closing_budget P col (input_budget P col) inst output hi segment lanes hs hl
    committed c hc) _

theorem equations (P : Nat) (col : Nat → K) (rest : List (Option E))
    (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256)
    (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) col z.2.2 ∧
        ¬ PublicStatement.holds (P+4) col z.2.1.1 z.2.1.2))
      (TablePoint.observedExecution (tablePhase rest) check code input) hist ≤
      ((instanceRate (P+4)).next (rowVerifierRate P)).escape := by
  rw [table_phase_eq]
  apply TablePoint.execution_bound P (fun z => openings (P+4) col z.2 ∧
    ¬ PublicStatement.holds (P+4) col z.1.1 z.1.2) check code input W hist
  intro layout bus hh hf fresh
  let r := rowVerifierRate P
  apply TablePoint.stages_with_survival P col layout bus input hh hf W.decoded fresh _
    (PublicStatement.statement_discrepancy _ _) (ExactZero.loss (P+4))
    (fun δ hn => ExactZero.zero_test δ (P+4) (P+4) [] (by simp) hn) r.survive r.escape
  · rw [add_comm, r.total]
  · intro pt ys plen width initial t
    simpa only [true_implies] using
      native_verifier P col pt ys plen width W.decoded t initial

theorem closed (P : Nat) :
    ((instanceRate (P+4)).next (rowVerifierRate P)).escape =
      1 - avoid 1^(P+4+1) * (avoid 5 * ((avoid 46 * (avoid 2^(P+1) * avoid 35))^12 * avoid 20)) := by
  have zeroCount : (LayerSurvival.counted 0 (Nat.zero_le _)).survive = 1 := by
    simpa only [LayerSurvival.counted, errE, Nat.cast_zero, zero_mul, zero_add] using
      (LayerSurvival.counted 0 (Nat.zero_le _)).total
  have scalar : ExactZero.survival = avoid 1 := ExactZero.native_rate
  rw [Rate.closed]
  simp only [instanceRate, rowVerifierRate, layerRate, Rate.next, Rate.repeat_survive, zeroCount,
    one_mul, counted_survival, scalar, pow_succ (avoid 1) (P+4), mul_assoc]

/-- The fixed candidate stack determines its full state and output columns.
Every padded message and path on those rows is covered jointly. The wire
prover's reported outputs in the execution remain fully adaptive. -/
theorem padded_execution (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (q : Column (verifierLayout prog s).stackLog) (rest : List (Option E)) (input : PublicInput)
    (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (s.τ 5) ∧ openings (s.τ 5) (qkOf (verifierLayout prog s) q) z.2.2 ∧
        DerivedDigest.wrongReplay prog s q))
      (TablePoint.observedExecution (tablePhase rest) computedBytecodeValue
        (bytecodeWords prog) (publicInputDigest input)) hist ≤
      1 - avoid 1^(s.τ 5+1) * (avoid 5 * ((avoid 46 * (avoid 2^(s.τ 5-3) * avoid 35))^12 * avoid 20)) := by
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  let P := s.τ 5 - 4
  have height : P+4 = s.τ 5 := Nat.sub_add_cancel (by omega)
  have bound := equations P (qkOf (verifierLayout prog s) q) rest computedBytecodeValue
    (bytecodeWords prog) (publicInputDigest input) W hist
  rw [closed, height, show P+1 = s.τ 5-3 by omega] at bound
  apply le_trans _ bound
  apply DerivedDigest.raw_mono
  intro z _
  apply indE_mono
  rintro ⟨hz, opened, bad⟩
  exact ⟨hz, opened, fun claims => DerivedDigest.invalid_of_wrong_replay prog s q bad claims.2⟩

end AnnexC.RowComposition
