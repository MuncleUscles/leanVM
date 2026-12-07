import NativeRowExecution
import NativeReachableBatch

/-! Transport the stable-table calculation through the native ring switch and WHIR opening.
The surviving witness belongs to the candidate list of the word actually committed. -/
namespace AnnexC.RowCommitment
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.CommitmentSelection
open AnnexC.RootSoundness
open scoped ENNReal

noncomputable def keccakCost (P : Nat) : ℝ≥0∞ :=
  ExactZero.loss (P+4) + ((RowComposition.rowVerifierRate P).escape + errE 2)

theorem stages (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (d : Digest256) : FixedBound prog s P rate d (keccakCost P) := by
  intro q ood bus hf S h
  apply stages_bound_of prog s q P ht rate ood bus hf d S h
  intro pt out len width prior fresh bad
  exact keccak_stack_bound_of prog s q P ht pt out len rate prior ood S fresh _
    (by simpa only [true_implies] using
      RowComposition.native_verifier P (qkOf (verifierLayout prog s) q) pt out len width S fresh bad)

/-- On every admitted header, the paired layer bound enters the commitment-opening estimate
at its actual height. No honest-opening hypothesis is imposed on the prover. -/
theorem committed_root (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (empty : commits h = [])
    (words : validWords (verifierLayout prog s) rate (publicInputDigest input) S h) :
    let μ := (verifierLayout prog s).stackLog
    expect S (CommitmentSelection.withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r t => indE (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits t) 0),
        allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + keccakCost (s.τ 5-4) +
        (errE 17272 + 953764*((2 : ℝ≥0∞)⁻¹)^125) := by
  obtain ⟨lo, _⟩ := KeccakHeight.height_range prog s ha
  have ht : s.τ 5 = s.τ 5-4+4 := (Nat.sub_add_cancel (by omega)).symm
  have lok : LeanVM.Protocol.EndToEnd.Front.LayoutOk s := ⟨ha.1, ha.2.1, ha.2.2.1⟩
  have built : buildLayout (bytecodeWords prog) s.logMem (tableRows s) = some (verifierLayout prog s) := by
    simp only [buildLayout_eq, lok, ↓reduceIte]
  exact NativeReachableBatch.from_width _ NativeReachableBatch.opening prog s _ ht (Claims.buildLayout_ok built)
    rate adm input S h empty words _ (stages prog s _ ht rate (publicInputDigest input))
open AnnexC.LayerSurvival

private theorem rate_survival (P : Nat) :
    (RowComposition.rowVerifierRate P).survive =
      avoid 1 * (avoid 5 * ((avoid 46 * (avoid 2^(P+1) * avoid 35))^12 * avoid 20)) := by
  have zeroCount : (LayerSurvival.counted 0 (Nat.zero_le _)).survive = 1 := by
    simpa only [LayerSurvival.counted, errE, Nat.cast_zero, zero_mul, zero_add] using
      (LayerSurvival.counted 0 (Nat.zero_le _)).total
  simp only [RowComposition.rowVerifierRate,RowComposition.layerRate,Rate.next,Rate.repeat_survive,
    zeroCount,one_mul,counted_survival]

theorem cost_mono {P Q : Nat} (order : P ≤ Q) : keccakCost P ≤ keccakCost Q := by
  have loss : Monotone ExactZero.loss := monotone_nat_of_le_succ (fun i => le_self_add)
  apply add_le_add (loss (Nat.add_le_add_right order 4))
  apply add_le_add _ le_rfl
  rw [Rate.closed,Rate.closed,rate_survival,rate_survival]
  apply tsub_le_tsub_left
  have avoid2 : avoid 2 ≤ 1 := by
    let r := LayerSurvival.counted 2 (by rw [card_E]; decide)
    exact (counted_survival 2 _ ▸ (le_add_self.trans_eq r.total : r.survive ≤ 1))
  have p := pow_le_pow_of_le_one zero_le avoid2 (Nat.add_le_add_right order 1)
  gcongr

/-- All adaptive signed scalar and commitment replies from the original verifier entry.
The out-of-domain separation and WHIR opening budgets authenticate the candidate stack. -/
theorem signed_all (prog : LeanIsaProgram) (input : PublicInput) (r : ExtractedCommitments.Replies) :
    let code := bytecodeWords prog
    let d := publicInputDigest input
    SignedVerifier.rawExpect (ExtractedCommitments.prover (verifyExecution computedBytecodeValue code d) r)
      (fun z t => indE (¬AnnouncedSoundness.good prog z t)) (observed code d) [] ≤
        errE 240030 + keccakCost 19 + (errE 17272 + 953764*((2 : ℝ≥0∞)⁻¹)^125) := by
  dsimp only
  let d := publicInputDigest input
  let W := ExtractedCommitments.prover (verifyExecution computedBytecodeValue (bytecodeWords prog) d) r
  apply AnnouncedSoundness.signed_all_of_root _ prog input W (fun l lr _ ret => ExtractedCommitments.valid _ _ _ l lr ret)
  intro s ha rate adm h empty words
  obtain ⟨_,hi⟩ := KeccakHeight.height_range prog s ha
  exact (committed_root prog s ha rate adm input W.decoded h empty words).trans
    (add_le_add (add_le_add (CommittedSoundness.separation adm) (cost_mono (by omega))) le_rfl)
end AnnexC.RowCommitment
