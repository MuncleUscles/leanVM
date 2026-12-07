import RingOpening
import LeanVM.Protocol.EndToEnd.Front.OodBind
import LeanVM.Protocol.Whir.Params.Deployed

/-! Binding Annex C to the post-commitment candidate selected by the native OOD claim. -/
namespace AnnexC.CommitmentSelection
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening
open scoped ENNReal

theorem finish_mem (layout : Layout) (rate : Nat) (prior : List ColumnClaim) (ood : Verifier.StackClaim)
    (r : Result) {cs : List Verifier.StackClaim} {l : List Ev}
    (h : (finish layout rate prior ood r).after l = some (.ret cs)) : ood ∈ cs := by
  simp only [finish,VerifierProgram.bind_eq,VerifierProgram.pure_eq] at h
  obtain ⟨⟨t,w⟩,_,_,_,_,hc⟩ := after_bind_ret h
  obtain ⟨_,_,_,_,_,hv⟩ := after_bind_ret hc
  obtain ⟨_,rfl⟩ := after_ret_eq hv
  simp

theorem returned_ood (layout : Layout) (rate : Nat) (ood : Verifier.StackClaim)
    (bus : BusResult) (input : Digest256) {obs : StackObservation} {l : List Ev}
    (h : (stages layout rate ood bus input).after l = some (.ret obs)) : ood ∈ obs.2 := by
  simp only [stages,VerifierProgram.bind_eq,VerifierProgram.pure_eq] at h
  obtain ⟨_,_,_,_,_,h⟩ := after_bind_ret h
  obtain ⟨_,_,_,_,_,h⟩ := after_bind_ret h
  obtain ⟨_,_,_,_,_,h⟩ := after_bind_ret h
  obtain ⟨_,_,_,_,hc,h⟩ := after_bind_ret h
  obtain ⟨_,rfl⟩ := after_ret_eq h
  exact finish_mem _ _ _ _ _ hc

/-- A fixed-stack error bound uniform in the opening claim, table prover and prior history. -/
def FixedBound (prog : LeanIsaProgram) (s : Sizes) (P rate : Nat) (input : Digest256) (cost : ℝ≥0∞) : Prop :=
  ∀ (q : Column (verifierLayout prog s).stackLog) (ood : Verifier.StackClaim) (bus : BusResult),
    opKeccak < bus.forms.length → ∀ (S : Strategy) (h : List Ev),
    expect S (stages (verifierLayout prog s) rate ood bus input) h (fun r _ => indE
      (allHold q r.2 ∧ ¬ PublicStatement.holds (P+4) (qkOf (verifierLayout prog s) q) r.1.1 r.1.2)) ≤ cost

private theorem legacy_bound (prog : LeanIsaProgram) (s : Sizes) (P rate : Nat)
    (ht : s.τ 5 = P+4) (input : Digest256) :
    FixedBound prog s P rate input (ExactZero.loss (P+4) + errE (24*(P+4)+940)) :=
  fun q ood bus hf S h => stages_bound prog s q P ht rate ood bus hf input S h

set_option maxHeartbeats 900000 in
/-- After a separating OOD point, the error is charged once even if the commitment
has a whole list of nearby stacks. The candidate in the event is existential. -/
theorem selected_of_stages (prog : LeanIsaProgram) (s : Sizes) (P : Nat)
    (rate : Nat) (bus : BusResult) (hf : opKeccak < bus.forms.length) (input : Digest256)
    (cands : Set (Column (verifierLayout prog s).stackLog)) (z : List E) (y : E)
    (sep : OodSep cands z) (S : Strategy) (h : List Ev)
    (cost : ℝ≥0∞) (bound : FixedBound prog s P rate input cost) :
    expect S (stages (verifierLayout prog s) rate (oodClaim z y) bus input) h (fun r _ => indE
      (∃ q ∈ cands, allHold q r.2 ∧ ¬ PublicStatement.holds (P+4)
          (qkOf (verifierLayout prog s) q) r.1.1 r.1.2)) ≤ cost := by
  classical
  let layout := verifierLayout prog s
  let p := stages layout rate (oodClaim z y) bus input
  let left := oodCands cands z y
  let chosen : Column layout.stackLog := if ex : left.Nonempty then ex.choose else ⟨Vector.replicate _ 0⟩
  have uniqueLeft {a : Column layout.stackLog} (ha : a ∈ left) : a = chosen := by
    have ex : left.Nonempty := ⟨a,ha⟩
    have hc : ex.choose ∈ left := ex.choose_spec
    rw [show chosen = ex.choose by simp only [chosen,dite_eq_left ex]]
    exact hc.2.2 a ha.1 ha.2.1
  refine le_trans ?_ (bound chosen (oodClaim z y) bus hf S h)
  apply le_of_le_of_eq (expect_shift p S h _ _ 0 ?_) (add_zero _)
  intro l r hr _
  rw [add_zero]
  apply indE_mono
  rintro ⟨a,ha,held,wrong⟩
  have answer := held _ (returned_ood _ _ _ _ _ hr)
  exact uniqueLeft (mem_oodCands_of_sep sep ha answer) ▸ And.intro held wrong

theorem selected (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (bus : BusResult) (hf : opKeccak < bus.forms.length) (input : Digest256)
    (cands : Set (Column (verifierLayout prog s).stackLog)) (z : List E) (y : E)
    (sep : OodSep cands z) (S : Strategy) (h : List Ev) :
    expect S (stages (verifierLayout prog s) rate (oodClaim z y) bus input) h (fun r _ => indE
      (∃ q ∈ cands, allHold q r.2 ∧ ¬ PublicStatement.holds (P+4)
          (qkOf (verifierLayout prog s) q) r.1.1 r.1.2)) ≤ ExactZero.loss (P+4) + errE (24*(P+4)+940) :=
  selected_of_stages prog s P rate bus hf input cands z y sep S h _ (legacy_bound prog s P rate ht input)

/-- The suffix after committing the level-zero word, with the original OOD claim
and all of the subsequent verifier instructions. -/
noncomputable def afterCommit (check : List K → List E → E → VerifierProgram Unit)
    (layout : Layout) (rate : Nat) (input : Digest256) : VerifierProgram StackObservation := do
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance check layout
  stages layout rate ood bus input

set_option maxHeartbeats 900000 in
theorem after_commit_of_stages (prog : LeanIsaProgram) (s : Sizes) (P : Nat)
    (rate : Nat) (check : List K → List E → E → VerifierProgram Unit) (input : Digest256)
    (cands : Set (Column (verifierLayout prog s).stackLog)) (finite : cands.Finite)
    (L : Nat) (card : cands.ncard ≤ L) (height : (verifierLayout prog s).stackLog ≠ 0)
    (S : Strategy) (h : List Ev) (b : ℝ≥0∞) (bound : FixedBound prog s P rate input b) :
    expect S (afterCommit check (verifierLayout prog s) rate input) h (fun r _ => indE
      (∃ q ∈ cands, allHold q r.2 ∧ ¬ PublicStatement.holds (P+4)
          (qkOf (verifierLayout prog s) q) r.1.1 r.1.2)) ≤
      oodError L (verifierLayout prog s).stackLog + b := by
  classical
  let layout := verifierLayout prog s
  let μ := layout.stackLog
  let bad := fun r : StackObservation => indE (∃ q ∈ cands, allHold q r.2 ∧
      ¬ PublicStatement.holds (P+4) (qkOf layout q) r.1.1 r.1.2)
  let h₀ := h++[.grind Whir.oodGrindingBits]
  let miss := fun z : List E => indE (¬ OodSep cands z)
  have samples := samples_expect (samplesOnly_sampleN μ) S (fun z _ => miss z) h₀ []
  rw [List.append_nil] at samples
  have frac : expect S (sampleChallenges μ) h₀ (fun z _ => miss z) ≤ oodError L μ := by
    rw [samples]
    have lim := escRet_oodSep_le finite card height (fun z _ => OodSep cands z) h₀ (fun _ _ hz => hz)
    unfold escRet at lim
    have val : (fun z (_ : List Ev) => miss z) =
        (fun z (_ : List Ev) => if OodSep cands z then (0 : ℝ≥0∞) else 1) := by
      funext z _; by_cases hz : OodSep cands z <;> simp [miss,indE,hz]
    rw [val]
    exact lim
  simp only [afterCommit,Front.readOod_eq,VerifierProgram.bind_eq,expect_bind]
  change expect S (sampleChallenges μ) h₀ _ ≤ oodError L μ + b
  refine le_trans (expect_shift _ _ _ _ (fun z _ => miss z) b ?_) (add_le_add frac le_rfl)
  intro _ z _ hist
  change expect S (verifyBusBalance check layout) _ _ ≤ miss z + b
  by_cases hs : OodSep cands z
  · rw [show miss z = 0 from indE_of_not (not_not_intro hs),zero_add]
    apply TablePoint.bus_forms
    intro bus fresh hf
    exact selected_of_stages prog s P rate bus hf input cands z _ hs S fresh b bound
  · rw [show miss z = 1 from indE_of hs]
    apply le_trans _ le_self_add
    apply TablePoint.bus_forms
    intro bus fresh _
    apply cap
    intro _ _; exact indE_le_one _

theorem after_commit_bound (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (check : List K → List E → E → VerifierProgram Unit) (input : Digest256)
    (cands : Set (Column (verifierLayout prog s).stackLog)) (finite : cands.Finite)
    (L : Nat) (card : cands.ncard ≤ L) (height : (verifierLayout prog s).stackLog ≠ 0)
    (S : Strategy) (h : List Ev) :
    expect S (afterCommit check (verifierLayout prog s) rate input) h (fun r _ => indE
      (∃ q ∈ cands, allHold q r.2 ∧ ¬ PublicStatement.holds (P+4)
          (qkOf (verifierLayout prog s) q) r.1.1 r.1.2)) ≤
      oodError L (verifierLayout prog s).stackLog + (ExactZero.loss (P+4) + errE (24*(P+4)+940)) :=
  after_commit_of_stages prog s P rate check input cands finite L card height S h _
    (legacy_bound prog s P rate ht input)

/-- The suffix after the verifier has announced its layout and inverse rate. -/
noncomputable def withRoot (check : List K → List E → E → VerifierProgram Unit)
    (layout : Layout) (rate : Nat) (input : Digest256) : VerifierProgram StackObservation := do
  commitStack layout.stackLog rate
  afterCommit check layout rate input

/-- Prepending the real size announcement recovers verifyExecution instruction for instruction. -/
theorem whole (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256) :
    ((readAnnouncedSizes code).bind fun lr => (withRoot check lr.1 lr.2 input).bind fun _ => .ret ()) =
    verifyExecution check code input := by
  rw [← RingOpening.forget_eq]
  simp only [execution,withRoot,afterCommit,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

/-- At every successful root read the prover commits exactly the word chosen at
this history. Rejecting shapes contribute zero. -/
theorem commit_expect {α : Type} (S : Strategy) (μ rate : Nat) (h : List Ev)
    (p : VerifierProgram α) (pay : α → List Ev → ℝ≥0∞) (b : ℝ≥0∞)
    (capRoot : ∀ level rest, Whir.ladder μ rate = some (level::rest) →
      let sh := levelShape μ level (2^level.fold)
      expect S p (h++[.commit sh.1 sh.2 (S.word h)]) pay ≤ b) :
    expect S ((commitStack μ rate).bind fun _ => p) h pay ≤ b := by
  unfold commitStack
  cases cfg : Whir.ladder μ rate with
  | none => exact zero_le
  | some levels =>
    cases levels with
    | nil => exact zero_le
    | cons l ls => exact capRoot l ls cfg

/-- The probability now quantifies over every nearby stack of the word actually committed
by the signed-wire prover. The deployed list threshold and cardinality bound come from WHIR. -/
theorem committed_digest_of_stages (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (W : SignedVerifier.WireProver) (h : List Ev) (b : ℝ≥0∞)
    (bound : FixedBound prog s P rate (publicInputDigest input) b) :
    let μ := (verifierLayout prog s).stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (W.word h)
    SignedVerifier.rawExpect W (fun r : StackObservation => fun _ => indE
      (∃ q ∈ C, allHold q r.2 ∧ DerivedDigest.wrongReplay prog s q))
      (withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + b := by
  let layout := verifierLayout prog s
  let μ := layout.stackLog
  let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (W.word h)
  obtain ⟨finite,card⟩ := Whir.Params.candidates_facts adm (W.word h)
  have height : μ ≠ 0 := by
    have low := adm.1
    change Whir.minLogStack ≤ μ at low
    simp only [Whir.minLogStack] at low
    omega
  apply le_trans (SignedVerifier.raw_le _ _ _ _)
  apply commit_expect
  intro lv _ _
  let shape := levelShape μ lv (2^lv.fold)
  let hist := h++[.commit shape.1 shape.2 (W.word h)]
  apply le_trans _ (after_commit_of_stages prog s P rate computedBytecodeValue (publicInputDigest input)
    C finite _ card height W.decoded hist b bound)
  apply le_of_le_of_eq (expect_shift _ _ _ _ _ 0 ?_) (add_zero _)
  intro _ r _ _
  rw [add_zero]
  apply indE_mono
  rintro ⟨q,hq,hold,wrong⟩
  exact ⟨q,hq,hold,fun eq => DerivedDigest.invalid_of_wrong_replay prog s q wrong (ht.symm ▸ eq.2)⟩

theorem committed_digest (prog : LeanIsaProgram) (s : Sizes) (P : Nat) (ht : s.τ 5 = P+4)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate) (input : PublicInput)
    (W : SignedVerifier.WireProver) (h : List Ev) :
    let μ := (verifierLayout prog s).stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (W.word h)
    SignedVerifier.rawExpect W (fun r : StackObservation => fun _ => indE
      (∃ q ∈ C, allHold q r.2 ∧ DerivedDigest.wrongReplay prog s q))
      (withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h ≤
      oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss (P+4) + errE (24*(P+4)+940)) :=
  committed_digest_of_stages prog s P ht rate adm input W h _ (legacy_bound prog s P rate ht (publicInputDigest input))

end AnnexC.CommitmentSelection
