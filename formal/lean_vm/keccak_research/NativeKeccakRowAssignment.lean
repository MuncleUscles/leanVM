import CommittedRows
import ScoredKeccakRows

namespace AnnexC.NativeKeccakRowAssignment
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params AgreementStack OracleComp OracleSpec
open scoped ENNReal
open B_be674dcfd18dccf8df0e8af7116f69897372e17e10fcf4538f932f0459f64718.AnnexC.KeccakRowAssignment
  (HashRow admissibleRow matched checkedTable)

private abbrev portableRun := @B_be674dcfd18dccf8df0e8af7116f69897372e17e10fcf4538f932f0459f64718.AnnexC.KeccakRowAssignment.run
private abbrev portableCell := @B_be674dcfd18dccf8df0e8af7116f69897372e17e10fcf4538f932f0459f64718.AnnexC.KeccakRowAssignment.cell

theorem run_eq (prog : LeanIsaProgram) {κ : Nat} (mem : MemoryImage κ) (n : Nat) (r : Registers K) :
    portableRun (Registers.final prog) (step prog mem) n r = run prog mem n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    change (if r = Registers.final prog then none else (step prog mem r).bind _) = _
    rw [Semantics.run]
    split <;> try rfl
    cases h : step prog mem r with
    | none => rfl
    | some v => exact ih v

set_option maxHeartbeats 1000000 in
theorem cell_eq (L : Fin 25 → K) (u : K) (o : Bool) (c : Fin 13) :
    ((laneCells L o u c).limb 0,(laneCells L o u c).limb 1) = portableCell L u o c := by
  cases o <;> fin_cases c <;> rfl

structure Call where
  reg : Registers K
  om : Fin 4 → K
  tail : K
  b : K
  cap : K
  out : K
  i : Bool
  o : Bool
  oc : KeccakOutputCells

noncomputable def callAt {prog : LeanIsaProgram} (t : Execution prog) (j : Fin t.stepCount) : Option Call := do
  let r ← run prog t.memory j Registers.initial
  match ← prog.fetch r.pc with
  | .keccak om tail b cap out i o oc => return ⟨r,om,tail,b,cap,out,i,o,oc⟩
  | _ => none

private theorem call_eq {prog : LeanIsaProgram} {t : Execution prog} {j : Fin t.stepCount}
    {a : Call} (h : callAt t j = some a) :
    run prog t.memory j Registers.initial = some a.reg ∧ prog.fetch a.reg.pc =
      some (.keccak a.om a.tail a.b a.cap a.out a.i a.o a.oc) := by
  unfold callAt at h
  simp only [Bind.bind] at h
  obtain ⟨r,hr,v⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ins,hi,h⟩ := Option.bind_eq_some_iff.mp v
  cases ins <;> try contradiction
  cases h
  exact ⟨hr,hi⟩

noncomputable def visits {prog : LeanIsaProgram} (t : Execution prog) : Finset (Fin t.stepCount) :=
  Finset.univ.filter fun j => (callAt t j).isSome

noncomputable def reads {prog : LeanIsaProgram} (t : Execution prog) (j : Fin t.stepCount) (c : Fin 13) :=
  (callAt t j).bind fun a => (t.memory.read (a.reg.fp * keccakInputCellOffset a.om a.tail a.b a.cap c)).map
    fun v => (v.limb 0,v.limb 1)

noncomputable def layoutOf {prog : LeanIsaProgram} (t : Execution prog) (j : Fin t.stepCount) :=
  ((callAt t j).map Call.i).getD false

noncomputable def row {prog : LeanIsaProgram} (s : Sizes) (q : Column (leanIsaμ prog s))
    (x : Fin (s.rows 5)) := keccakRowAt (witnessOf prog s q) (CommittedRows.rawAt prog s q x)

noncomputable def view {prog : LeanIsaProgram} (s : Sizes) (q : Column (leanIsaμ prog s))
    (x : Fin (s.rows 5)) : HashRow (Registers K) K :=
  let r := row s q x
  ⟨⟨r.pc,r.fp⟩,r.inLanes,r.free,r.outLanes⟩

noncomputable def perm (L : Fin 25 → K) := stateLanes (keccakF1600 (laneState L))

def ports {prog : LeanIsaProgram} (s : Sizes) (q : Column (leanIsaμ prog s))
    (t : Execution prog) (j : Fin t.stepCount) (x : Fin (s.rows 5)) : Prop :=
  let r := row s q x
  ∃ a, callAt t j = some a ∧ r.oms = a.om ∧ r.otail = a.tail ∧ r.ob8 = a.b ∧
    r.ocap = a.cap ∧ r.oout = a.out ∧ KeccakBindings t.memory r a.i a.o a.oc ∧
    CommittedRows.typedRow r = DerivedDigest.stackRow prog s (fromI prog s q) (Fin.castLE (s.rows_le 5) x)

noncomputable abbrev ok {prog : LeanIsaProgram} (s : Sizes) (q : Column (leanIsaμ prog s))
    (t : Execution prog) := admissibleRow (view s q) (reads t) (layoutOf t) perm (ports s q t)

theorem covered {prog : LeanIsaProgram} {input : PublicInput} {s : Sizes}
    {q : Column (leanIsaμ prog s)} {t : Execution prog} (hs : s.Admissible prog)
    (hm : M3Holds (leanIsaInstance prog s) input q)
    (rep : AssignmentRepresents (witnessOf prog s q) t) (valid : ValidExecution prog input t) :
    ∀ j ∈ visits t, ∃ x, run prog t.memory j Registers.initial = some (view s q x).registers ∧ ok s q t j x := by
  intro j hj
  obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hj).2
  obtain ⟨hr,fetch⟩ := call_eq ha
  obtain ⟨x,lanes,pc,fp,om,tail,b,cap,out,bound⟩ :=
    CommittedRows.covers_of_m3 hs hm rep valid _ _ _ _ _ _ _ _ _ _ j.isLt hr fetch
  have sat := satisfiedBy_witnessOf prog s q hs hm
  have mem : CommittedRows.rawAt prog s q x ∈ keccakRows (witnessOf prog s q) := by
    rw [CommittedRows.raw_table prog s q hs,List.mem_ofFn]
    exact ⟨x,rfl⟩
  refine ⟨x,?_,?_,sat.keccak_valid _ mem, a,ha,om,tail,b,cap,out,bound,lanes⟩
  · rw [hr]
    apply congrArg some
    cases hreg : a.reg with
    | mk r f => simp only [hreg] at pc fp; rw [← pc,← fp]; rfl
  · intro c
    simp only [reads,layoutOf,ha,Option.bind_some,Option.map_some,Option.getD_some]
    have cell := bound.in_eq c
    rw [fp,om,tail,b,cap] at cell
    rw [cell,Option.map_some]
    exact congrArg some (cell_eq _ _ _ _)

def assigned {prog : LeanIsaProgram} (s : Sizes) (q : Column (leanIsaμ prog s)) (t : Execution prog) : Prop :=
  ∃ pick : {j // j ∈ visits t} ↪ Fin (s.rows 5), (visits t).card ≤ s.rows 5 ∧ ∀ j,
    run prog t.memory j.val Registers.initial = some (view s q (pick j)).registers ∧ ok s q t j.val (pick j) ∧
    ∀ i, run prog t.memory j.val Registers.initial = some (view s q i).registers → ok s q t j.val i →
      pick j ≤ i ∧ (row s q (pick j)).inLanes = (row s q i).inLanes ∧ (row s q (pick j)).outLanes = (row s q i).outLanes

theorem assigned_of_m3 {prog : LeanIsaProgram} {input : PublicInput} {s : Sizes}
    {q : Column (leanIsaμ prog s)} {t : Execution prog} (hs : s.Admissible prog)
    (hm : M3Holds (leanIsaInstance prog s) input q)
    (rep : AssignmentRepresents (witnessOf prog s q) t) (valid : ValidExecution prog input t) : assigned s q t := by
  have halt := (run_eq prog t.memory t.stepCount Registers.initial).trans valid.2
  have hb := checkedTable halt (visits t) (view s q) (reads t) (layoutOf t) perm (ports s q t)
  let live := matched (Registers.final prog) Registers.initial (step prog t.memory) (visits t)
    (fun x => (view s q x).registers) (ok s q t)
  have all : live = visits t := by
    ext j
    simp only [live,matched,Finset.mem_filter]
    constructor
    · exact And.left
    · intro hj
      obtain ⟨x,hx,hg⟩ := covered hs hm rep valid j hj
      exact ⟨hj,x,(run_eq _ _ _ _).trans hx,hg⟩
  let allocation (v : Finset (Fin t.stepCount)) : Prop :=
    ∃ pick : {j // j ∈ v} ↪ Fin (s.rows 5), v.card ≤ s.rows 5 ∧ ∀ j,
      run prog t.memory j.val Registers.initial = some (view s q (pick j)).registers ∧ ok s q t j.val (pick j) ∧
      ∀ i, run prog t.memory j.val Registers.initial = some (view s q i).registers → ok s q t j.val i →
        pick j ≤ i ∧ (row s q (pick j)).inLanes = (row s q i).inLanes ∧ (row s q (pick j)).outLanes = (row s q i).outLanes
  have found : allocation live := by
    obtain ⟨_,pick,cap,good⟩ := hb
    refine ⟨pick,cap,?_⟩
    intro j
    obtain ⟨h,hg,alts⟩ := good j
    exact ⟨(run_eq _ _ _ _).symm.trans h,hg,fun i hi ok' => alts i ((run_eq _ _ _ _).trans hi) ok'⟩
  change allocation (visits t)
  exact all ▸ found

/-- In the compiled signed verifier's single-permutation experiment, this is
acceptance without one nearby committed stack representing the production
execution, every padded replay on that stack and a distinct canonical index for
each executed hash instruction. -/
def lacksAssignment (z : ExperimentOutcome) : Prop :=
  z.accepted ∧ ¬ ∃ (x : Selection) (s : Sizes) (q : Column (leanIsaμ z.program s))
      (t : Execution z.program), transcriptSelection newtonNearDecoder z.program z.input
        (permutationQueries z.transcript) z.proof = some x ∧
      x.stack ∈ Candidates x.layout.stackLog x.rate (thr0Of x.layout.stackLog x.rate) x.word ∧
      s.Admissible z.program ∧ (∃ h : x.layout = verifierLayout z.program s,
        q = toI z.program s (h ▸ x.stack)) ∧ M3Holds (leanIsaInstance z.program s) z.input q ∧
      ¬ DerivedDigest.wrongReplay z.program s (fromI z.program s q) ∧
      execution z.program z.input x = some t ∧ transcriptExtractor z.program z.input z.transcript z.proof = some t ∧
      AssignmentRepresents (witnessOf z.program s q) t ∧ ValidExecution z.program z.input t ∧
      assigned s q t ∧ (z.program = Guest.guestProgram → MainDaHash.BindsVisits t)

theorem lacksRows_of (z : ExperimentOutcome) (bad : lacksAssignment z) : CommittedRows.lacksRows z := by
  refine ⟨bad.1,?_⟩
  rintro ⟨x,s,q,t,sel,near,hs,hq,m3,rows,run,prod,rep,valid,_,da⟩
  exact bad.2 ⟨x,s,q,t,sel,near,hs,hq,m3,rows,run,prod,rep,valid,assigned_of_m3 hs m3 rep valid,da⟩

theorem signed_bound (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[lacksAssignment z] ≤ knowledgeSoundnessBound Q :=
  (prEvent_mono _ _ _ lacksRows_of).trans (CommittedRows.signed_bound A Q budget)

theorem signed_105 (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) (limit : Q ≤ 1032191) :
    Pr{let z ← Substitution.experiment A}[lacksAssignment z] ≤ ((2 : ℝ≥0∞)⁻¹)^105 :=
  (prEvent_mono _ _ _ lacksRows_of).trans (CommittedRows.signed_105 A Q budget limit)

end AnnexC.NativeKeccakRowAssignment
