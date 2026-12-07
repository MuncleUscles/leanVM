import CommitmentSelection
import LeanVM.Protocol.Whir.Params.Iface

namespace AnnexC.WhirOpening
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram
open AnnexC.RingOpening AnnexC.VerifierBound
open LeanVM.Protocol.Whir.Sound
open scoped ENNReal

/-- The actual weight returned by onStack is affine in each variable, including for
columns that are present with fewer coordinates than the enclosing verifier stack. -/
theorem placement_weight (layout : Layout) (c : ColumnClaim) (sc : Verifier.StackClaim)
    (someClaim : c.onStack layout = some sc) : Whir.Sound.IsMultiaffine layout.stackLog sc.1 := by
  unfold ColumnClaim.onStack at someClaim
  cases h : layout.placements.getD c.column none with
  | none => rw [h] at someClaim; contradiction
  | some pl =>
    simp only [h,Option.map_some,Option.some.injEq] at someClaim
    subst sc
    exact isMultiaffine_eqEval_any Whir.Params.openingIface _ _

/-- This list is the literal filter-map of the verifier. -/
def claims (layout : Layout) (prior : List ColumnClaim) (ood : Verifier.StackClaim)
    (r : Result) (v : E × (List E → E)) : List Verifier.StackClaim :=
  ringSwitchClaim layout v.1 v.2 :: (prior ++ r.1).filterMap (·.onStack layout) ++ [ood]

theorem finish_eq (layout : Layout) (rate : Nat) (prior : List ColumnClaim) (ood : Verifier.StackClaim)
    (r : Result) : finish layout rate prior ood r = do
      let v ← ringSwitch r.2.1 r.2.2
      let cs := claims layout prior ood r v
      let _ ← Whir.Sound.verifyStackedOpeningG layout.stackLog rate cs
      return cs := by
  simp only [finish,claims,VerifierProgram.bind_eq,VerifierProgram.pure_eq]
  apply congrArg (VerifierProgram.bind _)
  funext v
  rw [← Whir.Sound.verifyStackedOpeningG_unit]
  simp only [VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

/-- Every claim actually passed to WHIR has the required multiaffine weight. -/
theorem weights (layout : Layout) (prior : List ColumnClaim) (z : List E) (y : E)
    (r : Result) (v : E × (List E → E)) {events : List Ev}
    (returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v)) :
    ∀ c ∈ claims layout prior (oodClaim z y) r v, Whir.Sound.IsMultiaffine layout.stackLog c.1 := by
  intro c hc
  simp only [claims,List.cons_append,List.mem_cons,List.mem_append,List.mem_filterMap,
    List.not_mem_nil,or_false] at hc
  rcases hc with rfl | ⟨col,_,hc⟩ | rfl
  · exact Whir.Params.isMultiaffine_of_multilinear (ringSwitch_multilinear layout _ _ _ _ returned)
  · exact placement_weight layout col _ hc
  · exact isMultiaffine_eqEval_any Whir.Params.openingIface _ _

/-- The deployed WHIR specification, specialized to simultaneous truth of *all* returned
stack claims for one member of the root's real candidate list. The challenge group error
and batching lead are the exact parameters used by leanVM's deployed specification. -/
noncomputable def closing_spec (layout : Layout) (rate : Nat) (adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : Result) (v : E × (List E → E)) {events : List Ev}
    (returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v)) :
    let μ := layout.stackLog
    let cs := claims layout prior (oodClaim z y) r v
    Spec (Whir.Sound.verifyStackedOpeningG μ rate cs)
      (fun h => Whir.Sound.ShapeOK₀ μ rate (commits h))
      (fun _ h => ∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0),
        allHold q cs)
      εmsg (Whir.Sound.eBatch cs.length (Whir.Params.listMax₀ μ rate)) 0 := by
  classical
  let cs := claims layout prior (oodClaim z y) r v
  let bad := fun q : Column layout.stackLog => ¬ allHold q cs
  apply (Whir.Params.deployedStackedSpec adm cs (weights _ _ _ _ _ _ returned) bad).mono
  · intro h shape
    refine ⟨shape,?_⟩
    intro q _ hbad
    by_contra none
    apply hbad
    intro c hc
    exact Classical.byContradiction (fun no => none ⟨c,hc,no⟩)
  · intro trace h good
    have result := Whir.Params.traceGood_cands adm bad trace (commits h) good
    simpa only [bad,not_not] using result
  all_goals exact le_rfl

/-- Real shape and a successful return inside the deployed certificate's invariant
supply one candidate of the initial word that satisfies every claimed equality. -/
theorem witness (layout : Layout) (rate : Nat) (adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : Result) (v : E × (List E → E)) {events : List Ev}
    (returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v)) (h l : List Ev) (tr : WhirTrace)
    (reach : (verifyStackedOpeningG layout.stackLog rate (claims layout prior (oodClaim z y) r v)).Reach h l)
    (done_ : (verifyStackedOpeningG layout.stackLog rate (claims layout prior (oodClaim z y) r v)).after l = some (.ret tr))
    (ok : (closing_spec layout rate adm prior z y r v returned).D h l) :
    ∃ q ∈ Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) (wordOf (commits (h++l)) 0),
      allHold q (claims layout prior (oodClaim z y) r v) :=
  (closing_spec layout rate adm prior z y r v returned).post reach done_ ok

/-- The concrete 125-bit group bound includes the exact grinding discount of this boundary.
It bounds the certificate's potential at reachable, nonempty moves in its invariant. -/
theorem group_budget (layout : Layout) (rate : Nat) (adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : Result) (v : E × (List E → E)) {events : List Ev}
    (returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v)) (h l : List Ev)
    (reach : (verifyStackedOpeningG layout.stackLog rate (claims layout prior (oodClaim z y) r v)).Reach h l)
    (ne : l ≠ []) (move : EndsMove l) (ok : (closing_spec layout rate adm prior z y r v returned).D h l) :
    (2 : ℝ≥0∞)⁻¹ ^ grindBits l * (closing_spec layout rate adm prior z y r v returned).V h l ≤
      (2 : ℝ≥0∞)⁻¹ ^ 125 :=
  (closing_spec layout rate adm prior z y r v returned).bound reach ne move ok

noncomputable def finishTrace (layout : Layout) (rate : Nat) (prior : List ColumnClaim)
    (ood : Verifier.StackClaim) (r : Result) : VerifierProgram (List Verifier.StackClaim × WhirTrace) := do
  let v ← ringSwitch r.2.1 r.2.2
  let cs := claims layout prior ood r v
  let tr ← verifyStackedOpeningG layout.stackLog rate cs
  return (cs,tr)

theorem drop_trace (layout : Layout) (rate : Nat) (prior : List ColumnClaim)
    (ood : Verifier.StackClaim) (r : Result) :
    (finishTrace layout rate prior ood r).bind (fun x => .ret x.1) = finish layout rate prior ood r := by
  rw [finish_eq]
  simp only [finishTrace,VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- Retain the WHIR trace alongside the exact public point, output lanes and stack claims. -/
noncomputable def phases (layout : Layout) (rate : Nat) (ood : Verifier.StackClaim) (bus : BusResult)
    (input : Digest256) : VerifierProgram (StackObservation × WhirTrace) := do
  let evs ← Verifier.tablePhase layout bus
  let pub ← publicInputPhase layout input
  let r ← keccakPhase layout evs
  let (cs,tr) ← finishTrace layout rate (bus.claims ++ tableColumnClaims evs ++ pub) ood r
  return ((TablePoint.instanceClaim evs,cs),tr)

theorem phases_eq (layout : Layout) (rate : Nat) (ood : Verifier.StackClaim) (bus : BusResult) (input : Digest256) :
    (phases layout rate ood bus input).bind (fun x => .ret x.1) = stages layout rate ood bus input := by
  simp only [phases,stages,VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]
  refine congrArg (VerifierProgram.bind _) (funext fun evs => ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun pub => ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun r => ?_)
  rw [← drop_trace]
  simp only [VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

noncomputable def executionTrace (check : List K → List E → E → VerifierProgram Unit)
    (code : List K) (input : Digest256) : VerifierProgram ((Layout × StackObservation) × WhirTrace) := do
  let (layout,rate) ← readAnnouncedSizes code
  commitStack layout.stackLog rate
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance check layout
  let (ob,tr) ← phases layout rate ood bus input
  return ((layout,ob),tr)

theorem execution_projection (check : List K → List E → E → VerifierProgram Unit)
    (code : List K) (input : Digest256) :
    (executionTrace check code input).bind (fun x => .ret x.1) = RingOpening.execution check code input := by
  simp only [executionTrace,RingOpening.execution,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
  refine congrArg (VerifierProgram.bind _) (funext fun lr => ?_)
  obtain ⟨layout,rate⟩ := lr
  refine congrArg (VerifierProgram.bind _) (funext fun _ => ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun ood => ?_)
  refine congrArg (VerifierProgram.bind _) (funext fun bus => ?_)
  rw [← phases_eq]
  simp only [VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

theorem execution_eq_verifier (check : List K → List E → E → VerifierProgram Unit)
    (code : List K) (input : Digest256) :
    (executionTrace check code input).bind (fun _ => .ret ()) = verifyExecution check code input := by
  rw [← RingOpening.forget_eq,← execution_projection]
  simp only [VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

end AnnexC.WhirOpening
