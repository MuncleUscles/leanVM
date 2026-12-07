import NativeOodOccupancy

namespace AnnexC.OccupancyCommitment
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.CommitmentSelection
open AnnexC.RootSoundness
open scoped ENNReal

open AnnexC.NativeReachableBatch

theorem integrated_occupancy (error : ℝ≥0∞) (certified : ReachableOpeningBound error) (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (hl : Claims.LayoutOk (verifierLayout prog s))
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (shape : ShapeOK₀ (verifierLayout prog s).stackLog rate (commits h))
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S h)
    (cost : ℝ≥0∞) (staged : FixedBound prog s P rate (publicInputDigest input) cost) :
    let μ := (verifierLayout prog s).stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0)
    expect S (afterCommit computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r _ => indE (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      (1 + oodError (Whir.Params.listMax₀ μ rate) μ) * cost + error := by
  classical
  let layout := verifierLayout prog s
  let μ := layout.stackLog
  let d := publicInputDigest input
  let f := front layout d
  let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0)
  let failed := fun cs => ¬∃ q ∈ C, allHold q cs ∧ ¬DerivedDigest.wrongReplay prog s q
  let wrongEq := fun r : StackObservation => ∃ q ∈ C, allHold q r.2 ∧
    ¬ PublicStatement.holds (P+4) (qkOf layout q) r.1.1 r.1.2
  obtain ⟨finite,card⟩ := Whir.Params.candidates_facts adm (wordOf (commits h) 0)
  have height : μ ≠ 0 := by
    have low := adm.1
    change Whir.minLogStack ≤ μ at low
    simp only [Whir.minLogStack] at low; omega
  have moves := front_moves layout height d
  have fshape : WhirProbability.shaped f S h := fun _ _ _ _ _ at_ => False.elim (moves.after at_).1
  have eqBound := NativeOodOccupancy.after_commit prog s P rate computedBytecodeValue d C finite _ card height S h cost staged
  change expect S (afterCommit _ layout rate d) h (fun r _ => indE (failed r.2)) ≤ _
  refine le_trans ?_ (add_le_add eqBound le_rfl)
  rw [front_split,expect_bind,expect_bind]
  apply reachable_shift f S h fshape
  intro l req reach ret
  obtain ⟨⟨z,y,hood⟩,events,returned⟩ := request_shape _ _ ret
  have last : commits (h++l) = commits h := by rw [commits_append,moves.reach_commits reach,List.append_nil]
  have atRoot : ShapeOK₀ μ rate (commits (h++l)) := last ▸ shape
  let cs := req.claims layout
  let o : StackObservation := (req.instanceClaim,cs)
  let real := verifyStackedOpening μ rate cs
  let gh := verifyStackedOpeningG μ rate cs
  have form := words l req reach ret
  simp only [expect_bind]
  change expect S real (h++l) (fun _ _ => indE (failed cs)) ≤
    expect S real (h++l) (fun _ _ => indE (wrongEq o)) + error
  by_cases has : ∃ q ∈ C, allHold q cs
  · apply expect_shift
    intro _ _ _ _
    apply le_trans _ le_self_add
    apply indE_mono; intro no
    obtain ⟨q,hq,hold⟩ := has
    have wrong : DerivedDigest.wrongReplay prog s q :=
      Classical.byContradiction (fun good => no ⟨q,hq,hold,good⟩)
    exact ⟨q,hq,hold,fun e => DerivedDigest.invalid_of_wrong_replay prog s q wrong (ht.symm ▸ e.2)⟩
  · apply le_trans _ le_add_self
    have same : cs = WhirOpening.claims layout req.prior (oodClaim z y) req.keccak req.ring := by
      change WhirOpening.claims layout req.prior req.ood req.keccak req.ring = _
      rw [hood]
    have hw := width layout d hl l req ret
    have native := certified layout rate adm req.prior z y _ _ returned (same ▸ hw) S (h++l) atRoot
      (same ▸ form)
    dsimp only at native
    rw [←same,←verifyStackedOpeningG_unit,expect_bind] at native
    rw [show real = gh.bind (fun _ => .ret ()) from (verifyStackedOpeningG_unit μ rate cs).symm,expect_bind]
    refine le_trans ?_ native
    apply le_of_le_of_eq (reachable_shift gh S (h++l) form _ _ 0 ?_) (add_zero _)
    intro tail tr _ _
    change indE (failed cs) ≤ indE (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate)
      (wordOf (commits ((h++l)++tail)) 0), allHold q cs) + 0
    rw [add_zero,first_word atRoot tail,last,indE_of has]
    exact indE_le_one _


theorem from_occupancy (error : ℝ≥0∞) (certified : ReachableOpeningBound error) (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (hl : Claims.LayoutOk (verifierLayout prog s))
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (empty : commits h = [])
    (words : validWords (verifierLayout prog s) rate (publicInputDigest input) S h)
    (cost : ℝ≥0∞) (staged : FixedBound prog s P rate (publicInputDigest input) cost) :
    let μ := (verifierLayout prog s).stackLog
    expect S (withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r t => indE (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits t) 0),
        allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      (1 + oodError (Whir.Params.listMax₀ μ rate) μ) * cost + error := by
  let layout := verifierLayout prog s
  let μ := layout.stackLog
  let d := publicInputDigest input
  apply commit_expect
  intro lv rest cfg
  let sh := levelShape μ lv (2^lv.fold)
  let e := Ev.commit sh.1 sh.2 (S.word h)
  let t := h++[e]
  obtain ⟨width,opening⟩ := words lv rest cfg
  change Whir.ladder μ rate = some (lv::rest) at cfg
  have act : (commitStack μ rate).after [e] = some (.ret ()) := by
    simp [e,sh,commitStack,cfg,Verifier.liftOption,VerifierProgram.readCommitment,
      VerifierProgram.bind_eq,VerifierProgram.bind,VerifierProgram.after]
  have shapedRoot : ShapeOK₀ μ rate (commits t) := by
    rw [show commits t = commits [e] by simp [t,commits_append,empty]]
    apply Whir.Params.shape_commitStack adm (ha:=act)
    intro ht w W eq
    change Ev.commit sh.1 sh.2 (S.word h) = Ev.commit ht w W at eq
    injection eq with _ hw hW
    subst w
    subst W
    exact width
  have cmp := integrated_occupancy error certified prog s P ht hl rate adm input S t shapedRoot opening cost staged
  apply le_of_eq_of_le _ cmp
  apply suffix_congr
  intro a l
  change indE (¬∃ q ∈ Candidates μ rate _ (wordOf (commits (t++l)) 0), allHold q a.2 ∧ ¬DerivedDigest.wrongReplay prog s q) = _
  rw [first_word shapedRoot l]



private theorem scaled_budget :
    (1 + errE 240030) * (1503 / (2 : ℝ≥0∞)^128) + (errE 17272 + 953764*((2 : ℝ≥0∞)⁻¹)^125) ≤
      7648888 / (2 : ℝ≥0∞)^128 := by
  rw [AnnouncedSoundness.err_scale, AnnouncedSoundness.err_scale]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

/-- Arbitrary adaptive signed scalar and commitment replies. Successful paths
with no suitable committed stack include both an incorrect padded replay and
failure of the real WHIR opening to supply any witness. -/
theorem signed_all (prog : LeanIsaProgram) (input : PublicInput) (r : ExtractedCommitments.Replies) :
    let code := bytecodeWords prog
    let d := publicInputDigest input
    SignedVerifier.rawExpect (ExtractedCommitments.prover (verifyExecution computedBytecodeValue code d) r)
      (fun z t => indE (¬AnnouncedSoundness.good prog z t)) (observed code d) [] ≤
        7648888 / (2 : ℝ≥0∞)^128 := by
  dsimp only
  let d := publicInputDigest input
  let W := ExtractedCommitments.prover (verifyExecution computedBytecodeValue (bytecodeWords prog) d) r
  apply AnnouncedSoundness.signed_all_of_root _ prog input W (fun l lr _ ret => ExtractedCommitments.valid _ _ _ l lr ret)
  intro s ha rate adm h empty words
  obtain ⟨lo, hi⟩ := KeccakHeight.height_range prog s ha
  let P := s.τ 5 - 4
  have ht : s.τ 5 = P+4 := (Nat.sub_add_cancel (by omega)).symm
  have degree : 2*(P+4)+75 ≤ Fintype.card E := by rw [←ht, card_E]; omega
  have staged : CommitmentSelection.FixedBound prog s P rate d (1503/(2:ℝ≥0∞)^128) := by
    intro q ood bus hf S hist
    exact (StackSurvival.stages prog s q P ht degree rate ood bus hf d S hist).trans (StackSurvival.charge_cap P (ht ▸ hi))
  have lok : LeanVM.Protocol.EndToEnd.Front.LayoutOk s := ⟨ha.1, ha.2.1, ha.2.2.1⟩
  have built : buildLayout (bytecodeWords prog) s.logMem (tableRows s) = some (verifierLayout prog s) := by
    simp only [buildLayout_eq, lok, ↓reduceIte]
  have hl := Claims.buildLayout_ok built
  refine (from_occupancy _ opening prog s P ht hl rate adm input W.decoded h empty words _ staged).trans ?_
  refine le_trans (add_le_add ?_ le_rfl) scaled_budget
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (CommittedSoundness.separation adm)) zero_le


end AnnexC.OccupancyCommitment
