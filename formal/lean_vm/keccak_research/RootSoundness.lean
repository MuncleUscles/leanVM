import WhirProbability

namespace AnnexC.RootSoundness
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.CommitmentSelection
open scoped ENNReal

structure Request where
  ood : Verifier.StackClaim
  prior : List ColumnClaim
  instanceClaim : List E × List E
  keccak : Result
  ring : E × (List E → E)

def Request.claims (req : Request) (layout : Layout) : List Verifier.StackClaim :=
  WhirOpening.claims layout req.prior req.ood req.keccak req.ring

noncomputable def front (layout : Layout) (input : Digest256) : VerifierProgram Request := do
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance computedBytecodeValue layout
  let evs ← Verifier.tablePhase layout bus
  let pub ← publicInputPhase layout input
  let r ← keccakPhase layout evs
  let v ← ringSwitch r.2.1 r.2.2
  return ⟨ood,bus.claims ++ tableColumnClaims evs ++ pub,TablePoint.instanceClaim evs,r,v⟩

theorem front_split (layout : Layout) (rate : Nat) (input : Digest256) :
    afterCommit computedBytecodeValue layout rate input =
      (front layout input).bind (fun req => (verifyStackedOpening layout.stackLog rate (req.claims layout)).bind
        (fun _ => .ret (req.instanceClaim,req.claims layout))) := by
  simp only [afterCommit,stages,finish,Request.claims,WhirOpening.claims,front,VerifierProgram.bind_eq,
    VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

private theorem then_moves {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (hp : Moves G64 False (fun _ => True) (fun _ => False) p)
    (hf : ∀ a, Moves G64 False (fun _ => True) (fun _ => False) (f a)) :
    Moves G64 False (fun _ => True) (fun _ => False) (p >>= f) :=
  Moves.seq' (f:=f) hp fun a _ => hf a

theorem front_moves (layout : Layout) (height : layout.stackLog ≠ 0) (input : Digest256) :
    Moves G64 False (fun _ => True) (fun _ => False) (front layout input) := by
  unfold front
  with_reducible refine then_moves _ _ (moves_readOod_le (B:=64) (by decide) height) ?_
  intro ood
  with_reducible refine then_moves _ _ (moves_verifyBusBalance moves_computedBytecodeValue_le layout) ?_
  intro bus
  with_reducible refine then_moves _ _ (moves_tablePhase layout bus) ?_
  intro evs
  with_reducible refine then_moves _ _ (moves_publicInputPhase layout input) ?_
  intro pub
  with_reducible refine then_moves _ _ (moves_keccakPhase layout evs) ?_
  intro r
  with_reducible refine then_moves _ _ (moves_ringSwitch r.2.1 r.2.2) ?_
  intro v; exact Moves.ret trivial

theorem request_shape (layout : Layout) (input : Digest256) {l : List Ev} {req : Request}
    (hr : (front layout input).after l = some (.ret req)) :
    (∃ z y, req.ood = oodClaim z y) ∧
    ∃ t, (ringSwitch req.keccak.2.1 req.keccak.2.2).after t = some (.ret req.ring) := by
  simp only [front,VerifierProgram.bind_eq,VerifierProgram.pure_eq] at hr
  obtain ⟨ood,_,_,_,ho,hr⟩ := after_bind_ret hr
  obtain ⟨_,_,_,_,_,hr⟩ := after_bind_ret hr
  obtain ⟨_,_,_,_,_,hr⟩ := after_bind_ret hr
  obtain ⟨_,_,_,_,_,hr⟩ := after_bind_ret hr
  obtain ⟨r,_,_,_,_,hr⟩ := after_bind_ret hr
  obtain ⟨v,t,_,_,hv,hr⟩ := after_bind_ret hr
  obtain ⟨_,rfl⟩ := after_ret_eq hr
  refine ⟨?_,⟨t,hv⟩⟩
  rw [Front.readOod_eq] at ho
  obtain ⟨_,_,_,_,_,ho⟩ := after_bind_ret ho
  obtain ⟨z,_,_,_,_,ho⟩ := after_bind_ret ho
  obtain ⟨y,_,_,_,_,ho⟩ := after_bind_ret ho
  exact ⟨z,y,(after_ret_eq ho).2.symm⟩

private theorem avg_add (f : E → ℝ≥0∞) (b : ℝ≥0∞) :
    avgE (fun c => f c+b) ≤ avgE f + b := by
  have const := avgE_le_of_le (f:=fun _ => b) (c:=b) fun _ => le_rfl
  calc
    _ = avgE f + avgE (fun _ => b) := by unfold avgE; rw [Finset.sum_add_distrib,mul_add]
    _ ≤ _ := add_le_add le_rfl const

/-- Shift at the actual return history. This permits later claims to refer to the committed word. -/
theorem reachable_shift {α : Type} (P : VerifierProgram α) (S : Strategy) (h : List Ev)
    (shape : WhirProbability.shaped P S h) (u v : α → List Ev → ℝ≥0∞) (b : ℝ≥0∞)
    (ok : ∀ l a, P.Reach h l → P.after l = some (.ret a) → u a (h++l) ≤ v a (h++l) + b) :
    expect S P h u ≤ expect S P h v + b := by
  have go (p : VerifierProgram α) (l : List Ev) (reach : P.Reach h l) (at_ : P.after l = some p) :
      expect S p (h++l) u ≤ expect S p (h++l) v + b := by
    induction p generalizing l with
    | ret a => exact ok l a reach at_
    | fail => exact zero_le
    | read k ih =>
      let x := S.msg (h++l)
      simpa only [expect,evaluate,x,List.append_assoc] using
        ih x (l++[.read x]) (reach.read x at_) (by rw [after_append_single _ at_]; simp [VerifierProgram.after])
    | grind bits k ih =>
      simpa only [expect,evaluate,List.append_assoc] using
        ih (l++[.grind bits]) (reach.grind at_) (by rw [after_append_single _ at_]; simp [VerifierProgram.after])
    | commit hh w k ih =>
      let word := S.word (h++l)
      simpa only [expect,evaluate,word,List.append_assoc] using
        ih (l++[.commit hh w word]) (reach.commit word at_ (shape _ _ _ _ reach at_))
          (by rw [after_append_single _ at_]; simp [VerifierProgram.after])
    | sample k ih =>
      change avgE _ ≤ avgE _ + b
      apply le_trans _ (avg_add _ _)
      apply avgE_mono; intro x
      simpa only [List.append_assoc] using ih x (l++[.sample x]) (reach.sample x at_)
        (by rw [after_append_single _ at_]; simp [VerifierProgram.after])
    | query i ps k ih =>
      simp only [expect,evaluate]
      cases ha : answer (h++l) i ps with
      | none => exact zero_le
      | some rows =>
        simpa only [List.append_assoc] using ih rows (l++[.query rows]) (reach.query at_ ha)
          (by rw [after_append_single _ at_]; simp [VerifierProgram.after])
  simpa only [List.append_nil] using go P [] .nil (by simp [VerifierProgram.after])

theorem first_word {h : List Ev} {μ rate : Nat} (shape : ShapeOK₀ μ rate (commits h)) (l : List Ev) :
    wordOf (commits (h++l)) 0 = wordOf (commits h) 0 := by
  rw [commits_append]
  cases eq : commits h with
  | nil => have len := shape.1; simp [eq] at len
  | cons x xs => simp only [List.cons_append,wordOf,List.getElem?_cons_zero]

/-- An admissible opening uses a well-shaped word at every reachable WHIR commitment.
This is the width checked by the upstream commitment semantics on the same returned request. -/
def openingWords (layout : Layout) (rate : Nat) (input : Digest256) (S : Strategy) (h : List Ev) : Prop :=
  ∀ l req, (front layout input).Reach h l → (front layout input).after l = some (.ret req) →
    WhirProbability.shaped (verifyStackedOpeningG layout.stackLog rate (req.claims layout)) S (h++l)

/-- A concrete error guarantee for the real, unit-returning WHIR verifier. -/
abbrev OpeningBound (bound : ℝ≥0∞) : Prop := ∀ (layout : Layout) (rate : Nat) (_adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : VerifierBound.Result) (v : E × (List E → E))
    {events : List Ev} (_returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v))
    (S : Strategy) (h : List Ev) (_root : ShapeOK₀ layout.stackLog rate (commits h))
    (_form : WhirProbability.shaped (verifyStackedOpeningG layout.stackLog rate
      (WhirOpening.claims layout prior (oodClaim z y) r v)) S h),
    let μ := layout.stackLog
    let cs := WhirOpening.claims layout prior (oodClaim z y) r v
    expect S (verifyStackedOpening μ rate cs) h (fun _ hist => indE
      (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits hist) 0), allHold q cs)) ≤ bound

/-- Every returned stack claim must hold on one candidate whose every full padded replay has
the correct Keccak digest. The opening's failure to supply *any* candidate is counted as error. -/
theorem integrated_of_stages (error : ℝ≥0∞) (certified : OpeningBound error) (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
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
    have native := certified layout rate adm req.prior z y _ _ returned S (h++l) atRoot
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

theorem integrated_of_bound (error : ℝ≥0∞) (certified : OpeningBound error) (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (shape : ShapeOK₀ (verifierLayout prog s).stackLog rate (commits h))
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S h) :
    let μ := (verifierLayout prog s).stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0)
    expect S (afterCommit computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r _ => indE (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss (P+4) + errE (24*(P+4)+940)) +
        error :=
  integrated_of_stages error certified prog s P ht rate adm input S h shape words _
    (fun q ood bus hf T hist => stages_bound prog s q P ht rate ood bus hf _ T hist)

theorem integrated (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (shape : ShapeOK₀ (verifierLayout prog s).stackLog rate (commits h))
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S h) :
    let μ := (verifierLayout prog s).stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0)
    expect S (afterCommit computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r _ => indE (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss (P+4) + errE (24*(P+4)+940)) +
        WhirProbability.openingError :=
  integrated_of_bound _ WhirProbability.real_opening prog s P ht rate adm input S h shape words

/-- Only the part of each payoff reachable by extending the current history can affect its expectation. -/
theorem suffix_congr {α : Type} (P : VerifierProgram α) (S : Strategy) (h : List Ev)
    (u v : α → List Ev → ℝ≥0∞) (eq : ∀ a l, u a (h++l) = v a (h++l)) :
    expect S P h u = expect S P h v := by
  induction P generalizing h with
  | ret a => simpa only [expect,evaluate,List.append_nil] using eq a []
  | fail => rfl
  | read k ih => exact ih _ _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq a (.read _ :: l))
  | grind bits k ih => exact ih _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq a (.grind bits :: l))
  | commit ht w k ih => exact ih _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq a (.commit ht w _ :: l))
  | sample k ih =>
    exact congrArg avgE (funext fun x => ih x _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq a (.sample x :: l)))
  | query i ps k ih =>
    simp only [expect,evaluate]
    cases ans : answer h i ps with
    | none => rfl
    | some rows => exact ih rows _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq a (.query rows :: l))

/-- The actual commitment and opening words used by this strategy have their declared widths. -/
def validWords (layout : Layout) (rate : Nat) (input : Digest256) (S : Strategy) (h : List Ev) : Prop :=
  ∀ level rest, Whir.ladder layout.stackLog rate = some (level::rest) →
    let sh := levelShape layout.stackLog level (2^level.fold)
    WellShaped sh.2 (S.word h) ∧ openingWords layout rate input S (h++[.commit sh.1 sh.2 (S.word h)])

/-- Read the real root, then use the first commitment of the final history in the failure event. -/
theorem from_root_of_stages (error : ℝ≥0∞) (certified : OpeningBound error) (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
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
  have cmp := integrated_of_stages error certified prog s P ht rate adm input S t shapedRoot opening cost staged
  apply le_of_eq_of_le _ cmp
  apply suffix_congr
  intro a l
  change indE (¬∃ q ∈ Candidates μ rate _ (wordOf (commits (t++l)) 0), allHold q a.2 ∧ ¬DerivedDigest.wrongReplay prog s q) = _
  rw [first_word shapedRoot l]

theorem from_root_of_bound (error : ℝ≥0∞) (certified : OpeningBound error) (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (empty : commits h = [])
    (words : validWords (verifierLayout prog s) rate (publicInputDigest input) S h) :
    let μ := (verifierLayout prog s).stackLog
    expect S (withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r t => indE (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits t) 0),
        allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss (P+4) + errE (24*(P+4)+940)) +
        error :=
  from_root_of_stages error certified prog s P ht rate adm input S h empty words _
    (fun q ood bus hf T hist => stages_bound prog s q P ht rate ood bus hf _ T hist)

theorem from_root (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (S : Strategy) (h : List Ev) (empty : commits h = [])
    (words : validWords (verifierLayout prog s) rate (publicInputDigest input) S h) :
    let μ := (verifierLayout prog s).stackLog
    expect S (withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
      (fun r t => indE (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits t) 0),
        allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss (P+4) + errE (24*(P+4)+940)) +
        WhirProbability.openingError :=
  from_root_of_bound _ WhirProbability.real_opening prog s P ht rate adm input S h empty words

/-- Retain the announced layout, rate and returned stack claim list for the payoff. -/
noncomputable def observed (code : List K) (input : Digest256) :
    VerifierProgram ((Layout × Nat) × StackObservation) := do
  let lr ← readAnnouncedSizes code
  let z ← withRoot computedBytecodeValue lr.1 lr.2 input
  return (lr,z)

theorem erase_observed (code : List K) (input : Digest256) :
    (observed code input).bind (fun _ => .ret ()) = verifyExecution computedBytecodeValue code input := by
  rw [← whole]
  simp only [observed,VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- Start with an empty signed-wire transcript. On the specified announcement, an accepting
verification supplies a nearby stack satisfying the returned claims and every matching padded
Keccak path, except with this concrete honest-uniform interactive error. -/
theorem signed_execution (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (W : SignedVerifier.WireProver)
    (words : ∀ l, (readAnnouncedSizes (bytecodeWords prog)).Reach [] l →
      (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret (verifierLayout prog s,rate)) →
      validWords (verifierLayout prog s) rate (publicInputDigest input) W.decoded l) :
    let μ := (verifierLayout prog s).stackLog
    SignedVerifier.rawExpect W (fun z : (Layout × Nat) × StackObservation => fun t =>
      indE (z.1 = (verifierLayout prog s,rate) ∧ ¬∃ q ∈
        Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits t) 0),
        allHold q z.2.2 ∧ ¬DerivedDigest.wrongReplay prog s q))
      (observed (bytecodeWords prog) (publicInputDigest input)) [] ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss (P+4) + errE (24*(P+4)+940)) +
        WhirProbability.openingError := by
  apply le_trans (SignedVerifier.raw_le _ _ _ _)
  let hdr := readAnnouncedSizes (bytecodeWords prog)
  have mv := moves_readSizes (bytecodeWords prog)
  have wf : WhirProbability.shaped hdr W.decoded [] := fun _ _ _ _ _ at_ => False.elim (mv.after at_).1
  simp only [observed,VerifierProgram.bind_eq,VerifierProgram.pure_eq,expect_bind]
  apply le_of_le_of_eq (reachable_shift hdr _ [] wf _ (fun _ _ => 0) _ ?_) (by rw [expect_zero,zero_add])
  intro l lr reached ret
  simp only [List.nil_append,zero_add,expect,evaluate]
  by_cases same : lr = (verifierLayout prog s,rate)
  · subst lr
    simpa only [true_and] using from_root prog s P ht rate adm input W.decoded l (mv.reach_commits reached)
      (words l reached ret)
  · apply cap
    intro z t
    rw [indE_of_not (fun x => same x.1)]
    exact zero_le

end AnnexC.RootSoundness
