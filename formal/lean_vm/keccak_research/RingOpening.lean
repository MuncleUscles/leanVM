import SharpExecution
import LeanVM.Protocol.EndToEnd.Front.RingFidelity

/-! Bind the two terminal Annex C openings to the stack claims passed to the
pinned verifier's WHIR opening. The sixteen ring-switch samples are one group. -/
namespace AnnexC.RingOpening
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram
open AnnexC.Interactive AnnexC.VerifierBound
open scoped ENNReal

private theorem avg_shift (f : E → ℝ≥0∞) (b : ℝ≥0∞) : avgE (fun c => f c+b) ≤ avgE f+b := by
  have const := avgE_le_of_le (f:=fun _ => b) (c:=b) fun _ => le_rfl
  calc
    _ = avgE f + avgE (fun _ => b) := by unfold avgE; rw [Finset.sum_add_distrib,mul_add]
    _ ≤ _ := add_le_add le_rfl const

/-- A bound on the continuation need hold only for actual returns of the program. -/
theorem expect_shift {α : Type} (p : VerifierProgram α) (S : Strategy) (h : List Ev)
    (u v : α → List Ev → ℝ≥0∞) (b : ℝ≥0∞)
    (ok : ∀ l a, p.after l = some (.ret a) → ∀ t, u a t ≤ v a t + b) :
    expect S p h u ≤ expect S p h v + b := by
  induction p generalizing h with
  | ret a => exact ok [] a rfl h
  | fail => exact zero_le
  | read k ih => exact ih _ _ (fun l a e => ok (.read _ :: l) a e)
  | sample k ih =>
    change avgE (fun x => expect S (k x) (h++[.sample x]) u) ≤ avgE (fun x => expect S (k x) (h++[.sample x]) v) + b
    exact (avgE_mono (fun x => ih x _ (fun l a e => ok (.sample x :: l) a e))).trans (avg_shift _ _)
  | grind bits k ih => exact ih _ (fun l a e => ok (.grind bits :: l) a (by simpa [VerifierProgram.after] using e))
  | commit ht w k ih => exact ih _ (fun l a e => ok (.commit ht w (S.word h) :: l) a (by simpa [VerifierProgram.after] using e))
  | query i ps k ih =>
    simp only [expect,evaluate]
    cases ans : answer h i ps with
    | none => exact zero_le
    | some rows => exact ih _ _ (fun l a e => ok (.query rows :: l) a e)

theorem samples_expect {α : Type} {p : VerifierProgram α} (hp : SamplesOnly p)
    (S : Strategy) (pay : α → List Ev → ℝ≥0∞) (h l : List Ev) :
    expect S p (h++l) pay = retExp pay h l p := by
  induction hp generalizing l with
  | ret => rfl
  | sample hk ih =>
    change avgE _ = avgE _
    apply congrArg avgE; funext c
    simpa only [List.append_assoc] using ih c (l++[.sample c])

set_option maxHeartbeats 900000 in
/-- An incorrect vector of 64 slice claims induces a true claim on this same
stack with probability at most 2/|E| under the sixteen actual ring challenges. -/
theorem false_slices (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (pt sv : List E) (hp : pt.length = s.τ 5 + 6) (hs : sv.length = 64)
    (wrong : ¬ slicesTrue (s.τ 5) (qkOf (verifierLayout prog s) q) pt sv) (S : Strategy) (h : List Ev) :
    expect S (ringSwitch pt sv) h (fun r _ => indE
      (StackClaim.Holds _ (ringSwitchClaim (verifierLayout prog s) r.1 r.2) q)) ≤ errE 2 := by
  classical
  let layout := verifierLayout prog s
  let off := (blocks prog s).offset (keccakBlock prog s)
  let z := fun a : Column layout.stackLog => fun i : Fin 64 => sliceExt (s.τ 5) (qkAt off a) pt i
  let v := fun i : Fin 64 => sv.getD i.val 0
  let RC := fun (r : E × (List E → E)) (a : Column layout.stackLog) => StackClaim.Holds _ (ringSwitchClaim layout r.1 r.2) a
  have copied : List.ofFn v = sv := by
    apply List.ext_getElem (by simp [hs]); intro i hi hj
    rw [List.getElem_ofFn]
    simp only [v,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  have bad : z q ≠ v := by
    intro eq
    apply wrong; refine ⟨hp,hs,?_⟩
    intro i hi
    have hl := ringLayoutHyp_verifierLayout prog s
    have offeq : (layout.placement qkeccak).index = off := congrArg Placement.index hl.placement
    rw [qkOf_eq_qkAt,offeq]
    exact (congrFun eq ⟨i,hi⟩).symm
  have pre : RingPre {q} (fun _ => True) z v h := by
    intro a ha e; exact bad ((Set.mem_singleton_iff.mp ha) ▸ e.2)
  let program := (VerifierProgram.sampleChallenges 16).bind fun ch => VerifierProgram.ret (ringResult pt v ch)
  have only : SamplesOnly program := (samplesOnly_sampleN 16).bind fun _ => SamplesOnly.ret _
  have payoff : (fun r (t : List Ev) => if RingPost {q} (fun _ => True) RC r t then (0 : ℝ≥0∞) else 1) =
      (fun r _ => indE (RC r q)) := by
    funext r t; by_cases hold : RC r q <;> simp [RingPost,indE,hold]
  have pre' : RingPre {q} (fun _ => True) z v (h++[.grind Whir.batchGrindingBits]) := pre
  have esc := escRet_ring_le {q} (fun _ => True) z v RC
    (ringClaimBad_stack (ringLayoutHyp_verifierLayout prog s) hp v) (Set.finite_singleton q)
    (L₀:=1) (by simp) _ pre'
  unfold escRet at esc
  rw [payoff] at esc
  have same := samples_expect only S (fun r _ => indE (RC r q)) (h++[.grind Whir.batchGrindingBits]) []
  rw [List.append_nil] at same
  have group : expect S program (h++[.grind Whir.batchGrindingBits]) (fun r _ => indE (RC r q)) ≤ errE 2 := by
    rw [same]
    simpa only [Nat.cast_one,one_mul,errE,Nat.cast_ofNat,div_eq_mul_inv] using esc
  have progEq : ringSwitch pt sv = (grindProofOfWork Whir.batchGrindingBits).bind (fun _ => program) :=
    (congrArg (ringSwitch pt) copied.symm).trans (ringSwitch_eq_result pt v)
  change expect S (ringSwitch pt sv) h (fun r _ => indE (RC r q)) ≤ errE 2
  simp only [progEq,expect_bind]
  exact group


theorem cap {α : Type} (p : VerifierProgram α) (S : Strategy) (h : List Ev)
    (pay : α → List Ev → ℝ≥0∞) (b : ℝ≥0∞) (bound : ∀ a t, pay a t ≤ b) : expect S p h pay ≤ b := by
  have c := expect_shift p S h pay (fun _ _ => 0) b (fun _ a _ t => by simpa only [zero_add] using bound a t)
  simpa only [expect_zero,zero_add] using c

private theorem qk_on_stack (prog : LeanIsaProgram) (s : Sizes) (c : ColumnClaim) (hc : c.column = qkeccak) :
    c.onStack (verifierLayout prog s) = some (c.stackClaim (verifierLayout prog s)) := by
  let layout := verifierLayout prog s
  have width := congrArg Placement.variableCount (ringLayoutHyp_verifierLayout prog s).placement
  change (layout.placement qkeccak).variableCount = s.τ 5 + 6 at width
  unfold ColumnClaim.onStack ColumnClaim.stackClaim Layout.placement
  rw [hc]
  cases e : (verifierLayout prog s).placements.getD qkeccak none with
  | none =>
    change ((layout.placements.getD qkeccak none).getD default).variableCount = _ at width
    rw [e] at width
    change 0 = s.τ 5 + 6 at width
    omega
  | some _ => rfl

/-- The suffix of verifyExecution after the Keccak return. Keep the actual list
of claims submitted to verifyStackedOpening after that program returns. -/
noncomputable def finish (layout : Layout) (rate : Nat) (prior : List ColumnClaim) (ood : Verifier.StackClaim)
    (r : Result) : VerifierProgram (List Verifier.StackClaim) := do
  let (target,weight) ← ringSwitch r.2.1 r.2.2
  let claims := ringSwitchClaim layout target weight :: (prior ++ r.1).filterMap (·.onStack layout) ++ [ood]
  verifyStackedOpening layout.stackLog rate claims
  return claims

def allHold {μ : Nat} (q : Column μ) (cs : List Verifier.StackClaim) : Prop := ∀ c ∈ cs, StackClaim.Holds μ c q

private theorem suffix_le (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (r : Result) (points : ∀ c ∈ r.1, c.column = qkeccak ∧ c.point.length = s.τ 5 + 6)
    (lengths : r.2.1.length = s.τ 5 + 6 ∧ r.2.2.length = 64)
    (rate : Nat) (prior : List ColumnClaim) (ood : Verifier.StackClaim) (S : Strategy) (h : List Ev) :
    expect S (finish (verifierLayout prog s) rate prior ood r) h (fun cs _ => indE (allHold q cs)) ≤
      indE (openings (s.τ 5) (qkOf (verifierLayout prog s) q) r) + errE 2 := by
  let layout := verifierLayout prog s
  let col := qkOf layout q
  by_cases cols : ∀ c ∈ r.1, colTrue (s.τ 5) col c
  · by_cases bits : slicesTrue (s.τ 5) col r.2.1 r.2.2
    · rw [indE_of (show openings (s.τ 5) col r from ⟨cols,bits⟩)]
      exact (cap _ _ _ _ 1 (fun _ _ => indE_le_one _)).trans le_self_add
    · rw [indE_of_not (show ¬ openings (s.τ 5) col r from fun o => bits o.2),zero_add]
      simp only [finish,VerifierProgram.bind_eq,expect_bind]
      apply le_trans _ (false_slices prog s q _ _ lengths.1 lengths.2 bits S h)
      apply le_trans (expect_shift _ _ _ _ _ 0 ?_) (le_of_eq (add_zero _))
      intro _ y _ t
      rw [add_zero]
      apply cap
      intro _ _
      exact indE_mono fun yes => yes _ List.mem_cons_self
  · rw [indE_of_not (show ¬ openings (s.τ 5) col r from fun o => cols o.1),zero_add]
    simp only [finish,VerifierProgram.bind_eq,expect_bind]
    refine (cap _ _ _ _ 0 ?_).trans zero_le
    intro y t
    apply cap
    intro _ _
    apply le_of_eq; apply indE_of_not
    intro honest
    apply cols; intro c hc
    obtain ⟨key,len⟩ := points c hc
    refine ⟨key,len,(qkHolds_iff prog s q c key len).mp ?_⟩
    apply honest
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨c,List.mem_append_right _ hc,qk_on_stack prog s c key⟩))

/-- Transport a Keccak opening bound to the list checked by the real stacked-opening verifier. -/
theorem keccak_stack_bound_of (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (ht : s.τ 5 = P+4) (inst out : List E) (hi : inst.length = P+4)
    (rate : Nat) (prior : List ColumnClaim) (ood : Verifier.StackClaim) (S : Strategy) (h : List Ev)
    (cost : ℝ≥0∞) (keccak : expect S (verifyKeccak (P+4) inst out) h
      (fun r _ => indE (openings (P+4) (qkOf (verifierLayout prog s) q) r)) ≤ cost) :
    expect S ((verifyKeccak (P+4) inst out).bind (finish (verifierLayout prog s) rate prior ood)) h
      (fun cs _ => indE (allHold q cs)) ≤ cost + errE 2 := by
  let col := qkOf (verifierLayout prog s) q
  rw [expect_bind]
  refine le_trans (expect_shift _ S h _ (fun r _ => indE (openings (s.τ 5) col r)) (errE 2) ?_)
    (add_le_add (by simpa only [ht] using keccak) le_rfl)
  intro l r e t
  apply suffix_le
  · simpa only [hi,ht] using (retOK_verifyKeccak (P+4) inst out l r e)
  · simpa only [hi,ht] using (retOK_verifyKeccak_point (P+4) inst out (by omega) hi l r e)


/-- The actual 24-round reduction and its WHIR suffix, for any prior claims,
OOD claim and strategy. Charge the sixteen fresh ring samples once. -/
theorem keccak_stack_bound (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (ht : s.τ 5 = P+4) (inst out : List E) (hi : inst.length = P+4) (ho : out.length = 25)
    (rate : Nat) (prior : List ColumnClaim) (ood : Verifier.StackClaim) (S : Strategy) (h : List Ev)
    (bad : ¬ (outClaimsTrueMid (P+4) (qkOf (verifierLayout prog s) q) inst out ∧
      midAgree (P+4) (qkOf (verifierLayout prog s) q) inst)) :
    expect S ((verifyKeccak (P+4) inst out).bind (finish (verifierLayout prog s) rate prior ood)) h
      (fun cs _ => indE (allHold q cs)) ≤ errE (24*(P+4)+940) := by
  let col := qkOf (verifierLayout prog s) q
  have keccak := (verifier_budget_with_input P col (OpeningStrategy.input_budget P col) inst out hi ho).probability S h bad
  rw [show 24*(P+4)+940 = (24*(P+4)+938)+2 by omega, err_add]
  exact keccak_stack_bound_of prog s q P ht inst out hi rate prior ood S h _ keccak

private theorem uniform_shift (n : Nat) (f : List E → ℝ≥0∞) (pre : List E) (b : ℝ≥0∞) :
    TablePoint.uniform n (fun xs => f (pre++xs) + b) ≤ Native.draw f n pre + b := by
  induction n generalizing pre with
  | zero => simp [TablePoint.uniform,Native.draw]
  | succ n ih =>
    change avgE (fun c => TablePoint.uniform n (fun xs => f (pre++c::xs) + b)) ≤
      avgE (fun c => Native.draw f n (pre++[c])) + b
    exact (avgE_mono (fun c => by simpa only [List.append_assoc,List.singleton_append] using ih (pre++[c]))).trans (avg_shift _ _)

abbrev StackObservation := (List E × List E) × List Verifier.StackClaim

noncomputable def stages (layout : Layout) (rate : Nat) (ood : Verifier.StackClaim) (bus : BusResult)
    (input : Digest256) : VerifierProgram StackObservation := do
  let evs ← Verifier.tablePhase layout bus
  let pub ← publicInputPhase layout input
  let r ← keccakPhase layout evs
  let cs ← finish layout rate (bus.claims ++ tableColumnClaims evs ++ pub) ood r
  return (TablePoint.instanceClaim evs,cs)

set_option maxHeartbeats 550000 in
theorem stages_bound_of (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (ht : s.τ 5 = P+4) (rate : Nat) (ood : Verifier.StackClaim) (bus : BusResult)
    (hf : opKeccak < bus.forms.length) (input : Digest256) (S : Strategy) (h : List Ev)
    (b : ℝ≥0∞)
    (middle : ∀ pt out : List E, pt.length = P+4 → out.length = 25 → ∀ prior fresh,
      ¬ (outClaimsTrueMid (P+4) (qkOf (verifierLayout prog s) q) pt out ∧
        midAgree (P+4) (qkOf (verifierLayout prog s) q) pt) →
      expect S ((verifyKeccak (P+4) pt out).bind (finish (verifierLayout prog s) rate prior ood)) fresh
        (fun cs _ => indE (allHold q cs)) ≤ b) :
    expect S (stages (verifierLayout prog s) rate ood bus input) h (fun z _ => indE
      (allHold q z.2 ∧ ¬ PublicStatement.holds (P+4) (qkOf (verifierLayout prog s) q) z.1.1 z.1.2)) ≤
      ExactZero.loss (P+4) + b := by
  let layout := verifierLayout prog s
  let col := qkOf layout q
  obtain ⟨δ,nonzero,witness⟩ := PublicStatement.statement_discrepancy (P+4) col
  let f := fun pt => indE (ZeroOn δ pt (P+4))
  have height : layout.tableLogHeights[opKeccak]? = some (P+4) := by
    change (tableLogs s)[opKeccak]? = some (P+4)
    simpa [tableLogs,opKeccak] using ht
  simp only [stages,VerifierProgram.bind_eq,expect_bind]
  refine (TablePoint.marginal layout bus height hf S h _ (fun pt => f pt+b) ?_).trans ?_
  · intro evs hist len
    apply cap
    intro pub fresh
    let pt := (TablePoint.instanceClaim evs).1
    let out := (TablePoint.instanceClaim evs).2
    have width : out.length = 25 := by simp [out,TablePoint.instanceClaim]
    have phase : keccakPhase layout evs = verifyKeccak (P+4) pt out := by
      simp only [keccakPhase,pt,out,TablePoint.instanceClaim,List.getD_eq_getElem?_getD,height,Option.getD_some]
    rw [phase]
    by_cases hit : ZeroOn δ pt (P+4)
    · have hp : f pt = 1 := indE_of hit
      apply le_trans _ (le_trans (le_of_eq hp.symm) le_self_add)
      apply cap; intro r t; apply cap; intro cs t'; exact indE_le_one _
    · have hp : f pt = 0 := indE_of_not hit
      change _ ≤ f pt + b
      rw [hp,zero_add]
      change expect S (verifyKeccak (P+4) pt out) fresh (fun r t =>
        expect S (finish layout rate (bus.claims ++ tableColumnClaims evs ++ pub) ood r) t
          (fun cs _ => indE (allHold q cs ∧ ¬ PublicStatement.holds (P+4) col pt out))) ≤ b
      by_cases good : PublicStatement.holds (P+4) col pt out
      · apply le_trans _ (show (0:ℝ≥0∞) ≤ b from zero_le); apply cap; intro r t; apply cap; intro cs t'
        exact (indE_of_not (fun z => z.2 good)).le
      · have bad := fun agree => hit (witness pt out len ⟨agree,good⟩)
        have endBound := middle pt out len width (bus.claims ++ tableColumnClaims evs ++ pub) fresh bad
        rw [expect_bind] at endBound
        simp only [and_iff_left good]
        exact endBound
  · have draw := uniform_shift (P+4) f [] b
    simp only [List.nil_append] at draw
    exact draw.trans (add_le_add (ExactZero.zero_test δ (P+4) (P+4) [] (by simp) nonzero) le_rfl)

theorem stages_bound (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (ht : s.τ 5 = P+4) (rate : Nat) (ood : Verifier.StackClaim) (bus : BusResult)
    (hf : opKeccak < bus.forms.length) (input : Digest256) (S : Strategy) (h : List Ev) :
    expect S (stages (verifierLayout prog s) rate ood bus input) h (fun z _ => indE
      (allHold q z.2 ∧ ¬ PublicStatement.holds (P+4) (qkOf (verifierLayout prog s) q) z.1.1 z.1.2)) ≤
      ExactZero.loss (P+4) + errE (24*(P+4)+940) := by
  apply stages_bound_of prog s q P ht rate ood bus hf input S h
  intro pt out len width prior fresh
  exact keccak_stack_bound prog s q P ht pt out len width rate prior ood S fresh

/-- Observe the announced layout, table statement and WHIR claim list only on
successful return. Each instruction is the one in verifyExecution at d3228718. -/
noncomputable def execution (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256) :
    VerifierProgram (Layout × StackObservation) := do
  let (layout,rate) ← readAnnouncedSizes code
  commitStack layout.stackLog rate
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance check layout
  let z ← stages layout rate ood bus input
  return (layout,z)

private theorem return_unit (p : VerifierProgram Unit) : p.bind (fun _ => .ret ()) = p := by
  have same : (fun _ : Unit => (.ret () : VerifierProgram Unit)) = VerifierProgram.ret := by funext u; cases u; rfl
  rw [same,VerifierProgram.bind_ret]

theorem forget_eq (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256) :
    (execution check code input).bind (fun _ => .ret ()) = verifyExecution check code input := by
  simp only [execution,stages,finish,verifyExecution,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind,return_unit]

/-- With one fixed stack and its layout, a false public Keccak equation can
reach a successful WHIR return with every submitted stack claim true only
within this error. The truthful Keccak-opening hypothesis has been removed. -/
theorem execution_bound (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (ht : s.τ 5 = P+4) (input : PublicInput) (W : SignedVerifier.WireProver) (h : List Ev) :
    SignedVerifier.rawExpect W (fun z : Layout × StackObservation => fun _ => indE
      (z.1 = verifierLayout prog s ∧ allHold q z.2.2 ∧
       ¬ PublicStatement.holds (P+4) (qkOf (verifierLayout prog s) q) z.2.1.1 z.2.1.2))
      (execution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input)) h ≤
      ExactZero.loss (P+4) + errE (24*(P+4)+940) := by
  apply le_trans (SignedVerifier.raw_le _ _ _ _)
  simp only [execution,VerifierProgram.bind_eq,expect_bind]
  apply cap; rintro ⟨layout,rate⟩ hist
  apply cap; intro _ postCommit
  apply cap; intro ood fresh
  apply TablePoint.bus_forms; intro bus t ok
  by_cases same : layout = verifierLayout prog s
  · subst layout
    simpa only [VerifierProgram.pure_eq,expect,evaluate,true_and] using
      stages_bound prog s q P ht rate ood bus ok (publicInputDigest input) W.decoded t
  · refine (cap _ _ _ _ 0 ?_).trans zero_le
    intro z t'; exact (indE_of_not (fun h => same h.1)).le

/-- A wrong padded Keccak-256 digest on any complete path of the same stack.
The event checks the actual stack claim list returned after WHIR. -/
theorem padded_digest (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (ht : s.τ 5 = P+4) (input : PublicInput) (W : SignedVerifier.WireProver) (h : List Ev) :
    SignedVerifier.rawExpect W (fun z : Layout × StackObservation => fun _ => indE
      (z.1 = verifierLayout prog s ∧ allHold q z.2.2 ∧ DerivedDigest.wrongReplay prog s q))
      (execution computedBytecodeValue (bytecodeWords prog) (publicInputDigest input)) h ≤
      ExactZero.loss (P+4) + errE (24*(P+4)+940) := by
  apply le_trans _ (execution_bound prog s q P ht input W h)
  apply DerivedDigest.raw_mono; intro z _; apply indE_mono
  rintro ⟨hl,stack,wrong⟩
  exact ⟨hl,stack,fun eq => DerivedDigest.invalid_of_wrong_replay prog s q wrong (ht.symm ▸ eq.2)⟩

end AnnexC.RingOpening
