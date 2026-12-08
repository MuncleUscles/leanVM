import NativeGkrAccepted
import NativeCommittedSoundness

namespace AnnexC.GkrTransfer.Pow.Candidates
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakGkr
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Charge either false public Annex C equation on an accepting compiled run
whose returned openings hold for this column. The reported lanes themselves
are unrestricted. -/
theorem equations (P : Nat) (admitted : P+4 ≤ 23) (col : Nat → K)
    (prog : LeanIsaProgram) (input : Digest256) (a b : Four) (lo hi : E) (rest : List E)
    (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape) (hl : LayoutBounds lr.1)
    (hh : lr.1.tableLogHeights[opKeccak]? = some (P+4)) (low : lr.1.stackLog ≠ 0)
    (height : lr.1.stackLog ≤ Whir.maxLogStack) (S : Strategy) (h : List Ev) :
    mean ((Accepted.observed (bytecodeWords prog) input ⟨a.words++b.words++lo::hi::rest,os⟩).run [])
      (fun p => p.1.elim 0 (fun z => indE (openings (P+4) col z.2 ∧ ¬ PublicStatement.holds (P+4) col z.1.1 z.1.2))) ≤
        (2:ℝ≥0∞)⁻¹ ^ 152 := by
  apply (Accepted.acceptance_le _ _ _ _ _).trans
  apply Seeded.from_program prog input a b lo hi rest os lr shape sizes valid _
  intro v log fresh length
  apply PostCommit.transfer lr.1 input hl low height _ _ _ log rfl fresh length S h
  intro bus hf T hist
  apply (native_equations P col lr.1 bus input hh hf T hist).trans
  apply ENNReal.div_le_div_right
  exact_mod_cast (show 25*(P+4)+938 ≤ 1513 by omega)

private theorem expectation_union {A I : Type} (run : ProbComp A) (s : Finset I)
    (event : I → A → Prop) (b : ℝ≥0∞) (uniform : ∀ i ∈ s, mean run (fun a => indE (event i a)) ≤ b) :
    mean run (fun a => indE (∃ i ∈ s, event i a)) ≤ (s.card:ℝ≥0∞)*b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [indE,mean]
  | @insert i t hi ih =>
    have step : mean run (fun a => indE (∃ j ∈ insert i t, event j a)) ≤
        mean run (fun a => indE (event i a) + indE (∃ j ∈ t, event j a)) := by
      apply mean_le
      intro a _
      by_cases good : ∃ j ∈ insert i t, event j a
      · obtain ⟨j,hj,hj'⟩ := good
        rcases Finset.mem_insert.mp hj with rfl | mem
        · rw [indE_of hj']
          exact (indE_le_one _).trans le_self_add
        · rw [indE_of (show ∃ j ∈ t, event j a from ⟨j,mem,hj'⟩)]
          exact (indE_le_one _).trans le_add_self
      · rw [indE_of_not good]
        exact zero_le
    have parts : mean run (fun a => indE (event i a) + indE (∃ j ∈ t,event j a)) =
        mean run (fun a => indE (event i a)) + mean run (fun a => indE (∃ j ∈ t,event j a)) := by
      simp only [mean,mul_add,tsum_add]
    apply (step.trans_eq parts).trans
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (add_le_add (uniform i (Finset.mem_insert_self ..)) (ih fun j mem => uniform j (Finset.mem_insert_of_mem mem))).trans_eq (add_comm _ _)

/-- The level-zero WHIR list belongs to a fixed reference word. Any candidate
in that list may witness the event, and its wrong padded chain may be chosen
after execution. The observed tape and reference word are fixed before the IV. -/
theorem any_wrong_replay (P : Nat) (admitted : P+4 ≤ 23) (prog : LeanIsaProgram) (sz : Sizes)
    (ht : sz.τ 5 = P+4) (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate)
    (input : Digest256) (a b : Four) (lo hi : E) (rest : List E) (os : List (List Opening))
    (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some (verifierLayout prog sz,rate))
    (valid : commitShapeOf (verifierLayout prog sz).stackLog rate = some shape)
    (hl : LayoutBounds (verifierLayout prog sz))
    (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (W : Word) (S : Strategy) (h : List Ev) :
    let l := verifierLayout prog sz
    let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) W
    mean ((Accepted.observed (bytecodeWords prog) input ⟨a.words++b.words++lo::hi::rest,os⟩).run []) (fun p =>
      indE (∃ q ∈ C, ∃ z, p.1 = some z ∧ openings (P+4) (qkOf l q) z.2 ∧ DerivedDigest.wrongReplay prog sz q)) ≤
      (2:ℝ≥0∞)⁻¹^145 := by
  classical
  dsimp only
  let l := verifierLayout prog sz
  let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) W
  obtain ⟨fin,card⟩ := Whir.Params.candidates_facts adm W
  let N := fin.toFinset
  let run := (Accepted.observed (bytecodeWords prog) input ⟨a.words++b.words++lo::hi::rest,os⟩).run []
  let ev := fun (q : Column l.stackLog) (p : Option Observations × Edges) =>
    ∃ z, p.1 = some z ∧ openings (P+4) (qkOf l q) z.2 ∧ DerivedDigest.wrongReplay prog sz q
  have one (q : Column l.stackLog) : mean run (fun p => indE (ev q p)) ≤ (2:ℝ≥0∞)⁻¹^152 := by
    apply le_trans _ (equations P admitted (qkOf l q) prog input a b lo hi rest os (l,rate) shape
      sizes valid hl hh low height S h)
    apply mean_le
    rintro ⟨_|z,log⟩ _
    · apply (indE_of_not _).le
      rintro ⟨_,bad,_⟩; cases bad
    · apply indE_mono
      rintro ⟨x,hx,op,bad⟩
      cases Option.some.inj hx
      exact ⟨op,fun good => DerivedDigest.invalid_of_wrong_replay prog sz q bad (ht.symm ▸ good.2)⟩
  have cutoff : N.card ≤ 127 := by
    change fin.toFinset.card ≤ 127
    rw [← Set.ncard_eq_toFinset_card _ fin]
    exact card.trans (CommittedSoundness.list_limit adm)
  have both := expectation_union run N ev ((2:ℝ≥0∞)⁻¹^152) (fun q _ => one q)
  have same : (fun p => indE (∃ q ∈ C,ev q p)) = (fun p => indE (∃ q ∈ N,ev q p)) := by
    funext p; simp [N,C,l]
  change mean run (fun p => indE (∃ q ∈ C,ev q p)) ≤ _
  rw [same]
  apply both.trans
  apply (mul_le_mul_of_nonneg_right (show (N.card:ℝ≥0∞) ≤ 127 by exact_mod_cast cutoff) zero_le).trans
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv]

end AnnexC.GkrTransfer.Pow.Candidates
