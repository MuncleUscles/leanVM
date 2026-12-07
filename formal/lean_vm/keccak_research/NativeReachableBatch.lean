import NativeCommittedSoundness
import LeanVM.Protocol.EndToEnd.Sound.Returns
import LeanVM.Protocol.EndToEnd.Front.KeccakBridge

/-! Reachable batching width for the actual committed Keccak opening at d3228718.
The general WHIR interface accepts up to 512 claims. The composed verifier
constructs a smaller list from the bus, table, public, Keccak, ring and OOD phases. -/
namespace AnnexC.NativeReachableBatch
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.CommitmentSelection
open AnnexC.RootSoundness
open scoped ENNReal

private theorem toRet {α : Type} {q : α → Prop} {p : VerifierProgram α} (all : Claims.AllRet p q) :
    RetOK q p := by
  intro l
  induction l generalizing p with
  | nil =>
    intro a h
    simp only [VerifierProgram.after, Option.some.injEq] at h
    subst p
    cases all
    assumption
  | cons e l ih =>
    intro a h
    cases all <;> cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at h
    all_goals first
      | exact ih (by apply_assumption) a h
      | split at h <;> first | contradiction | exact ih (by assumption) a h

private theorem both {α : Type} {p : VerifierProgram α} {a b : α → Prop}
    (ha : RetOK a p) (hb : RetOK b p) : RetOK (fun x => a x ∧ b x) p :=
  fun l x h => ⟨ha l x h,hb l x h⟩

/-- Exactly 25 of the returned table claims refer to the Keccak output lanes.
The stack opening filters these lanes out. -/
private theorem table_width {layout : Layout} (hl : Claims.LayoutOk layout)
    {rows : List (List E × List E)} (hr : Claims.RowsOk rows) (n : (tableColumnClaims rows).length ≤ 153) :
    ((tableColumnClaims rows).filterMap (fun c => c.onStack layout)).length ≤ 128 := by
  let cs := tableColumnClaims rows
  rw [Claims.filterMap_onStack hl _ (Claims.tableClaims_lt hr),List.length_map]
  have lanes := Claims.lanes_eq (busClaims:=[]) (publicClaims:=[]) (by simp) (by simp) hr
  have laneCount := congrArg List.length lanes
  simp only [List.nil_append,List.append_nil,Claims.laneClaims,List.length_map,List.length_range] at laneCount
  have partition := List.length_eq_length_filter_add (l:=cs) (fun c => decide (c.column ∈ keccakOutputColumns))
  simp only [cs] at partition
  simp only [decide_not]
  omega

theorem width (layout : Layout) (input : Digest256) (hl : Claims.LayoutOk layout) :
    RetOK (fun req : Request => (req.claims layout).length ≤ 137) (front layout input) := by
  unfold front
  refine RetOK.bind_true fun ood => (both (retOK_verifyBusBalance _ _) (toRet (Claims.allRet_verifyBusBalance _ _))).bind fun bus hb => ?_
  have table : RetOK (fun rows => (tableColumnClaims rows).length ≤ 153)
      (Verifier.tablePhase layout bus) := by
    intro l rows h
    have r := retOK_tablePhase layout bus
    rw [Claims.tablePhaseClaims_eq] at r
    have size := r l _ (after_bind_of_after _ _ _ h)
    simpa only [List.length_append,Nat.add_le_add_iff_left] using size
  refine (both table (toRet (Claims.allRet_tablePhase hl hb.2))).bind fun rows ht => (retOK_publicInputPhase _ _).bind fun pub hp => ?_
  have kec : RetOK (fun r : Result => r.1.length ≤ 1) (keccakPhase layout rows) := by
    unfold keccakPhase
    split
    exact retOK_verifyKeccak_count _ _ _
  refine kec.bind fun r hk => RetOK.bind_true fun v => RetOK.ret ?_
  change (WhirOpening.claims layout (bus.claims ++ tableColumnClaims rows ++ pub) ood r v).length ≤ 137
  dsimp only [WhirOpening.claims]
  let f := fun c : ColumnClaim => c.onStack layout
  have busCap := (List.length_filterMap_le (f:=f) (l:=bus.claims)).trans hb.1
  have pubCap := (List.length_filterMap_le (f:=f) (l:=pub)).trans hp
  have kecCap := (List.length_filterMap_le (f:=f) (l:=r.1)).trans hk
  have tableCap := table_width hl ht.2 ht.1
  dsimp only [f] at busCap pubCap kecCap
  simp only [List.length_cons,List.length_append,List.length_nil,List.filterMap_append]
  omega

abbrev ReachableOpeningBound (bound : ℝ≥0∞) : Prop := ∀ (layout : Layout) (rate : Nat) (_adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : VerifierBound.Result) (v : E × (List E → E))
    {events : List Ev} (_returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v))
    (_hw : (WhirOpening.claims layout prior (oodClaim z y) r v).length ≤ 137)
    (S : Strategy) (h : List Ev) (_root : ShapeOK₀ layout.stackLog rate (commits h))
    (_form : WhirProbability.shaped (verifyStackedOpeningG layout.stackLog rate
      (WhirOpening.claims layout prior (oodClaim z y) r v)) S h),
    let μ := layout.stackLog
    let cs := WhirOpening.claims layout prior (oodClaim z y) r v
    expect S (verifyStackedOpening μ rate cs) h (fun _ hist => indE
      (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits hist) 0), allHold q cs)) ≤ bound


theorem batching {μ rate n : Nat} (adm : Whir.Admissible μ rate) (width : n ≤ 137) :
    eBatch n (Whir.Params.listMax₀ μ rate) ≤ errE 17272 := by
  have small : n-1 ≤ 136 := Nat.sub_le_sub_right width 1
  have count : (n-1)*Whir.Params.listMax₀ μ rate ≤ 17272 := Nat.mul_le_mul small (CommittedSoundness.list_limit adm)
  unfold eBatch errE
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) zero_le


theorem opening : ReachableOpeningBound (errE 17272 + 953764*((2 : ℝ≥0∞)⁻¹)^125) := by
  intro layout rate adm prior z y r v events returned hw S h root form
  dsimp only
  let cs := WhirOpening.claims layout prior (oodClaim z y) r v
  rw [←verifyStackedOpeningG_unit,expect_bind]
  have prob := WhirCharge.weighted_budget _ (WhirOpening.closing_spec layout rate adm prior z y r v returned)
    S h form ((2 : ℝ≥0∞)⁻¹^125) (fun l reach ne move at_ =>
      WhirOpening.group_budget _ _ _ _ _ _ _ _ returned h l reach ne move at_)
    953764 (WhirSchedule.ghost_charge _ _ _) root
  exact prob.trans (add_le_add (batching adm hw) le_rfl)

/-- Specialize the integration argument of RootSoundness.integrated_of_stages
to the claim lists returned by the verifier front end. -/
theorem integrated_width (error : ℝ≥0∞) (certified : ReachableOpeningBound error) (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (hl : Claims.LayoutOk (verifierLayout prog s))
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (shape : ShapeOK₀ (verifierLayout prog s).stackLog rate (commits h))
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S h)
    (cost : ℝ≥0∞) (staged : FixedBound prog s P rate (publicInputDigest input) cost) :
    let μ := (verifierLayout prog s).stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0)
    expect S (afterCommit computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r _ => indE (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + cost + error := by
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
  have eqBound := after_commit_of_stages prog s P rate computedBytecodeValue d C finite _ card height S h cost staged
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


theorem from_width (error : ℝ≥0∞) (certified : ReachableOpeningBound error) (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (hl : Claims.LayoutOk (verifierLayout prog s))
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (empty : commits h = [])
    (words : validWords (verifierLayout prog s) rate (publicInputDigest input) S h)
    (cost : ℝ≥0∞) (staged : FixedBound prog s P rate (publicInputDigest input) cost) :
    let μ := (verifierLayout prog s).stackLog
    expect S (withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r t => indE (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits t) 0),
        allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + cost + error := by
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
  have cmp := integrated_width error certified prog s P ht hl rate adm input S t shapedRoot opening cost staged
  apply le_of_eq_of_le _ cmp
  apply suffix_congr
  intro a l
  change indE (¬∃ q ∈ Candidates μ rate _ (wordOf (commits (t++l)) 0), allHold q a.2 ∧ ¬DerivedDigest.wrongReplay prog s q) = _
  rw [first_word shapedRoot l]


private theorem component_sum :
    errE 240030 + (1503 / (2 : ℝ≥0∞)^128) + (errE 17272 + 953764*((2 : ℝ≥0∞)⁻¹)^125) =
      7888917 / (2 : ℝ≥0∞)^128 := by
  rw [AnnouncedSoundness.err_scale, AnnouncedSoundness.err_scale, div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.inv_pow, show ((2 : ℝ≥0∞)⁻¹)^125 = (2 : ℝ≥0∞)^3 * ((2 : ℝ≥0∞)⁻¹)^128 from
      (AnnouncedSoundness.scale 3 125).symm]
  ring

/-- Arbitrary adaptive signed scalar and commitment replies. Successful paths
with no suitable committed stack include both an incorrect padded replay and
failure of the real WHIR opening to supply any witness. -/
theorem signed_all (prog : LeanIsaProgram) (input : PublicInput) (r : ExtractedCommitments.Replies) :
    let code := bytecodeWords prog
    let d := publicInputDigest input
    SignedVerifier.rawExpect (ExtractedCommitments.prover (verifyExecution computedBytecodeValue code d) r)
      (fun z t => indE (¬AnnouncedSoundness.good prog z t)) (observed code d) [] ≤
        7888917 / (2 : ℝ≥0∞)^128 := by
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
  refine (from_width _ opening prog s P ht hl rate adm input W.decoded h empty words _ staged).trans ?_
  exact (add_le_add (add_le_add (CommittedSoundness.separation adm) le_rfl) le_rfl).trans component_sum.le


end AnnexC.NativeReachableBatch
