import NativeGkrFinalWord

/-! The batching challenge of the native stacked opening. Source pin
d3228718029c792de015f75f469624ba2ac8f080, formal/Statement/Verifier/Whir.lean
lines 263–272 and formal/Statement/LeanVmVerifier.lean line 168. -/
namespace AnnexC.GkrTransfer.Pow.WhirBatch
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakGkr LeanVM.Wire LeanVM.Protocol.Whir.Sound
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Batch := List Verifier.StackClaim × E
def combined (b : Batch) : Verifier.StackClaim :=
  (fun point => dot (powers b.2 b.1.length) (b.1.map fun c => c.1 point),
   dot (powers b.2 b.1.length) (b.1.map (·.2)))

def draw (cs : List Verifier.StackClaim) : VerifierProgram Batch := do
  VerifierProgram.require (StackedOk cs)
  let r ← VerifierProgram.sampleChallenge
  return (cs, r)

noncomputable def throughBatch (layout : Layout) (d : Digest256) : VerifierProgram Batch :=
  (WhirClaims.capture layout d).bind fun z => draw (WhirClaims.claims layout z)

noncomputable def observed (lr : Layout × Nat) (d : Digest256) : VerifierProgram Batch := do
  let b ← throughBatch lr.1 d
  verifyWhir lr.1.stackLog lr.2 (combined b).2 (combined b).1
  return b

/-- Dropping the observed challenge recovers the original AST, including the
claim count check and every later WHIR opening and rejecting branch. -/
theorem erase (lr : Layout × Nat) (d : Digest256) :
    (observed lr d).bind (fun b => .ret b.1) = SignedWhir.afterRoot lr d := by
  simp only [SignedWhir.same_claims,WhirClaims.afterRoot,observed,throughBatch,draw,combined,
    verifyStackedOpening_nf,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

def hidden {μ : Nat} (C : Set (Column μ)) (b : Batch) : Prop :=
  ∃ q ∈ C, ¬RingOpening.allHold q b.1 ∧ StackClaim.Holds μ (combined b) q

attribute [local irreducible] Fintype.card Finset.card Set.ncard

attribute [local instance 2100] LeanVM.Parameters.instFintypeK

private theorem avg_of_count (p : E → Prop) [DecidablePred p] (n : Nat)
    (hc : (Finset.univ.filter p).card ≤ n) : avgE (fun r => indE (p r)) ≤ (n:ℝ≥0∞)/Fintype.card E := by
  let k := (Finset.univ.filter p).card
  have le : (k : ℝ≥0∞) ≤ (n : ℝ≥0∞) := Nat.cast_le.mpr hc
  have eq : avgE (fun r => indE (p r)) = (k:ℝ≥0∞) / Fintype.card E := by
    rw [ENNReal.div_eq_inv_mul]
    exact (card_filter_eq_avgE p).symm
  exact eq.le.trans (ENNReal.div_le_div_right le _)

/-- The set of false candidates can depend on all claims before the draw.
The eventual candidate can be selected after seeing the draw. -/
theorem chance {μ : Nat} (C : Set (Column μ)) (finite : C.Finite)
    (cs : List Verifier.StackClaim) :
    avgE (fun r => indE (hidden C (cs,r))) ≤
      ((C.ncard * (cs.length-1) : Nat) : ℝ≥0∞) / Fintype.card E := by
  classical
  let F := {q ∈ C | ¬RingOpening.allHold q cs}
  have sub : F ⊆ C := fun _ h => h.1
  have fin := finite.subset sub
  have bad (q : Column μ) (hq : q ∈ F) : ∃ c ∈ cs, ¬StackClaim.Holds μ c q := by
    by_contra! h
    exact hq.2 h
  have roots := card_batch_bad_le cs F fin bad
  have count : (Finset.univ.filter (fun r : E => hidden C (cs,r))).card ≤ C.ncard * (cs.length-1) := by
    apply le_trans (Finset.card_le_card ?_) (roots.trans (Nat.mul_le_mul_right _ (Set.ncard_le_ncard sub finite)))
    intro r hr
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hr ⊢
    obtain ⟨q,hq,falseClaim,trueBatch⟩ := hr
    exact ⟨q,⟨hq,falseClaim⟩,trueBatch⟩
  exact avg_of_count (fun r : E => hidden C (cs,r)) _ count

private abbrev PreFee := oodCost + busCost + (tableCost + 4 + NativeQueryBudget.reductionCost 27)
private abbrev Fee := PreFee + ringCost
private abbrev ScalarMoves {A : Type} (p : VerifierProgram A) :=
  Moves (· ≤ 64) False (fun _ => True) (fun _ => False) p

private theorem shape {A B : Type} (p : VerifierProgram A) (f : A → B) (n : Nat)
    (mapped : ScalarMoves (p.bind fun a => .ret (f a)) ∧ NoOpenA (p.bind fun a => .ret (f a)) ∧
      VerifierProgram.CostLE 0 (p.bind fun a => .ret (f a)) n) :
    ScalarMoves p ∧ NoOpenA p ∧ VerifierProgram.CostLE 0 p n := by
  induction p generalizing n with
  | ret | fail => exact ⟨trivial,trivial,trivial⟩
  | read k ih | sample k ih =>
    have next x := ih x _ ⟨mapped.1 x,mapped.2.1 x,mapped.2.2.2 x⟩
    exact ⟨fun x => (next x).1,fun x => (next x).2.1,mapped.2.2.1,fun x => (next x).2.2⟩
  | grind w k ih =>
    have next := ih _ ⟨mapped.1.2.2,mapped.2.1,mapped.2.2.2⟩
    refine ⟨⟨mapped.1.1,?_,next.1⟩,next.2.1,mapped.2.2.1,next.2.2⟩
    have hk := mapped.1.2.1
    cases k <;> exact hk
  | commit | query => exact mapped.2.1.elim

private theorem floor_project {A B : Type} (p : VerifierProgram A) (f : A → B) (n : Nat)
    (ok : GrindFloor (p.bind fun a => .ret (f a)) n) : GrindFloor p n := by
  induction p generalizing n with
  | ret | fail => exact ok
  | read k ih | sample k ih | query _ _ k ih => exact fun x => ih x _ (ok x)
  | grind w k ih => obtain ⟨t,le,rest⟩ := ok; exact ⟨t,le,ih t rest⟩
  | commit _ _ k ih => exact ih _ ok

private theorem captured (l : Layout) (d : Digest256) (hl : LayoutBounds l)
    (low : l.stackLog ≠ 0) (height : l.stackLog ≤ Whir.maxLogStack) :
    ScalarMoves (WhirClaims.capture l d) ∧ NoOpen (WhirClaims.capture l d) ∧
    VerifierProgram.CostLE 0 (WhirClaims.capture l d) Fee ∧ GrindFloor (WhirClaims.capture l d) 49 := by
  have m : ScalarMoves (PostCommit.throughKeccak l d) :=
    Moves.seq' (moves_readOod_le (by decide) low) fun _ _ => Moves.seq' (moves_verifyBusBalance moves_computedBytecodeValue l) fun bus _ => Table.stages_moves l bus d
  have o : NoOpen (PostCommit.throughKeccak l d) := NoOpen.bind (noOpen_readOod _) fun _ =>
    NoOpen.bind (noOpen_verifyBusBalance _) fun bus => Table.stages_scalar l bus d
  have mr : ScalarMoves (RingPrefix.throughRing l d) := Moves.seq' m fun z _ =>
    Moves.seq' (moves_ringSwitch z.2.2.1 z.2.2.2) fun _ _ => Moves.pure trivial
  have ro : NoOpen (RingPrefix.throughRing l d) := NoOpen.bind o fun z =>
    NoOpen.bind (noOpen_ringSwitch _ _) fun _ => noOpen_ret _
  have rc : VerifierProgram.CostLE 0 (RingPrefix.throughRing l d) Fee := by
    refine VerifierProgram.Costs.seq (PostCommit.prefix_cost l d hl height) (fun z _ => ?_) (by change PreFee ≤ PreFee + ringCost; omega)
    change VerifierProgram.CostLE 0 (RingPrefix.ring z) (PreFee+ringCost-PreFee)
    rw [Nat.add_sub_cancel_left]
    exact VerifierProgram.Costs.seq (costs_ringSwitch _ _) (fun _ _ => trivial) le_rfl
  have all := shape (WhirClaims.capture l d) Prod.fst Fee (by rw [WhirClaims.projection]; exact ⟨mr,(noOpen_iff _).1 ro,rc⟩)
  exact ⟨all.1,(noOpen_iff _).2 all.2.1,all.2.2,floor_project _ Prod.fst 49 (by rw [WhirClaims.projection]; exact RingPrefix.floor l d)⟩

private theorem draw_shape (cs : List Verifier.StackClaim) : ScalarMoves (draw cs) ∧ NoOpen (draw cs) ∧
    VerifierProgram.CostLE 0 (draw cs) 4 := by
  by_cases ok : StackedOk cs
  · simp only [draw,VerifierProgram.require,ok,↓reduceIte,VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
    exact ⟨fun _ => trivial,(noOpen_iff _).2 (fun _ => trivial),by exact ⟨le_rfl,fun _ => trivial⟩⟩
  · simp only [draw,VerifierProgram.require,ok,VerifierProgram.bind_eq,VerifierProgram.pure_eq]
    exact ⟨trivial,noOpen_fail,trivial⟩

theorem draw_error (l : Layout) (rate : Nat) (adm : Whir.Admissible l.stackLog rate) (w : Word)
    (cs : List Verifier.StackClaim) (S : Strategy) (h : List Ev) :
    let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) w
    expect S (draw cs) h (fun b _ => indE (hidden C b)) ≤ 64897 / (2:ℝ≥0∞)^128 := by
  dsimp only
  let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) w
  obtain ⟨fin,count⟩ := Whir.Params.candidates_facts adm w
  by_cases ok : StackedOk cs
  · simp only [draw,VerifierProgram.require,ok,↓reduceIte,VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
    change avgE (fun r => indE (hidden C (cs,r))) ≤ _
    apply (chance C fin cs).trans
    have n : C.ncard ≤ 127 := count.trans (CommittedSoundness.list_limit adm)
    have m : cs.length ≤ 512 := ok
    have bounds := Nat.mul_le_mul n (show cs.length-1 ≤ 511 by omega)
    rw [card_E,Nat.cast_pow,Nat.cast_ofNat]
    apply ENNReal.div_le_div_right
    exact_mod_cast (show C.ncard * (cs.length-1) ≤ 64897 from bounds)
  · simp only [draw,VerifierProgram.require,ok,VerifierProgram.bind_eq,VerifierProgram.pure_eq]
    exact zero_le

/-- From the actual commitment through the actual WHIR batching challenge.
There is a single fixed continuation tape on the shared permutation. The
candidate word is fixed at this entry, before the claims and challenge. -/
theorem from_commitment (l : Layout) (d : Digest256) (rate : Nat) (adm : Whir.Admissible l.stackLog rate)
    (w : Word) (hl : LayoutBounds l) (low : l.stackLog ≠ 0) (height : l.stackLog ≤ Whir.maxLogStack)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128) :
    let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) w
    real (fun b _ => indE (hidden C b)) (throughBatch l d) s log ≤ (2:ℝ≥0∞)⁻¹^161 := by
  dsimp only
  let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) w
  obtain ⟨moves,scalar,cost,floor⟩ := captured l d hl low height
  have m : ScalarMoves (throughBatch l d) := Moves.seq' moves fun z _ => (draw_shape _).1
  have o : NoOpen (throughBatch l d) := NoOpen.bind scalar fun z => (draw_shape _).2.1
  have c : VerifierProgram.CostLE 0 (throughBatch l d) (Fee + 4) := by
    apply VerifierProgram.Costs.seq cost _ (by omega)
    intro z _
    rw [Nat.add_sub_cancel_left]
    exact (draw_shape _).2.2
  have f : GrindFloor (throughBatch l d) 49 := by
    simpa only [throughBatch,VerifierProgram.bind_eq,Nat.add_zero] using floor_add floor (fun z => floor_zero (draw (WhirClaims.claims l z)))
  let base : Strategy := ⟨fun _ => 0,fun _ => w,fun _ => false⟩
  apply (Mirror.scaled (throughBatch l d) m o _ 49 c (by decide) f (fun b => indE (hidden C b))
    (fun _ => indE_le_one _) (64897/(2:ℝ≥0∞)^128) (fun T h => by
      simp only [throughBatch,expect_bind]
      exact RingOpening.cap _ T h _ _ (fun z hist => draw_error l rate adm w _ T hist))
    s log ground fresh length base []).trans
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_div]

abbrev End (A : Type) := Option (A × VerifierProgramState) × Edges
noncomputable def accepts (event : Batch → Prop) (z : End Batch) : ℝ≥0∞ :=
  z.1.elim 0 (fun u => indE (u.2.stream.isEmpty = true ∧ u.2.openings.isEmpty = true ∧ event u.1))

def forget (z : End Batch) : End (List Verifier.StackClaim) :=
  (z.1.map (fun v => (v.1.1,v.2)),z.2)

theorem observed_pay (lr : Layout × Nat) (d : Digest256) (s : VerifierProgramState) (log : Edges)
    (pay : End (List Verifier.StackClaim) → ℝ≥0∞) :
    mean ((Compile.run perm (observed lr d) s).run log) (fun z => pay (forget z)) =
      mean ((Compile.run perm (SignedWhir.afterRoot lr d) s).run log) pay := by
  rw [← erase,Accepted.run_seq,StateT.run_bind,mean_seq]
  congr 1; funext z
  rcases z with ⟨_|⟨b,t⟩,next⟩ <;> simp [Compile.run,StateT.run_pure,mean_ret,forget]

private theorem suffix_le (lr : Layout × Nat) (d : Digest256) (s : VerifierProgramState) (log : Edges)
    (event : Batch → Prop) :
    mean ((Compile.run perm (observed lr d) s).run log) (accepts event) ≤
      real (fun b _ => indE (event b)) (throughBatch lr.1 d) s log := by
  simp only [observed,real,VerifierProgram.bind_eq,VerifierProgram.pure_eq,Accepted.run_seq,StateT.run_bind,mean_seq]
  apply mean_le
  rintro ⟨_|⟨b,t⟩,next⟩ _
  · simp [StateT.run_pure,mean_ret,accepts,paid]
  · dsimp only
    rw [StateT.run_bind,mean_seq]
    apply mean_cap
    rintro ⟨_|⟨u,last⟩,done⟩
    · simp [StateT.run_pure,mean_ret,accepts,paid]
    · simp only [Compile.run,StateT.run_pure,mean_ret,accepts,paid,Option.elim_some]
      exact indE_mono fun yes => yes.2.2

noncomputable def wrong (prog : LeanIsaProgram) (sz : Sizes) (rate : Nat) (w : Word) (b : Batch) : Prop :=
  let l := verifierLayout prog sz
  ∃ q ∈ LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) w,
    StackClaim.Holds l.stackLog (combined b) q ∧ DerivedDigest.wrongReplay prog sz q

private theorem split_event (prog : LeanIsaProgram) (sz : Sizes) (rate : Nat) (w : Word) (z : End Batch) :
    let l := verifierLayout prog sz
    let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) w
    accepts (wrong prog sz rate w) z ≤ RingBinding.ended (FinalWord.wrong prog sz rate w) (forget z) +
      accepts (hidden C) z := by
  dsimp only
  rcases z with ⟨_|⟨b,t⟩,next⟩
  · exact zero_le
  · simp only [accepts,RingBinding.ended,forget,Option.map_some,Option.elim_some]
    by_cases h : t.stream.isEmpty = true ∧ t.openings.isEmpty = true ∧ wrong prog sz rate w b
    · obtain ⟨stream,paths,q,mem,fits,bad⟩ := h
      by_cases all : RingOpening.allHold q b.1
      · rw [indE_of (show t.stream.isEmpty = true ∧ t.openings.isEmpty = true ∧ FinalWord.wrong prog sz rate w b.1
           from ⟨stream,paths,q,mem,all,bad⟩)]
        exact (indE_le_one _).trans le_self_add
      · rw [indE_of (show t.stream.isEmpty = true ∧ t.openings.isEmpty = true ∧ hidden _ b
           from ⟨stream,paths,q,mem,all,fits⟩)]
        exact (indE_le_one _).trans le_add_self
    · rw [indE_of_not h]; exact zero_le

private abbrev limit := 2^128
private theorem numeric :
    127*(2:ℝ≥0∞)⁻¹^166 + (2:ℝ≥0∞)⁻¹^161 + (3*repeatCharge limit+(2:ℝ≥0∞)⁻¹^225) +
      (2:ℝ≥0∞)⁻¹^180 ≤ (2:ℝ≥0∞)⁻¹^158 := by
  have corr : correction KeccakState limit ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [limit])) (by finiteness)).mp
    norm_num [limit,ENNReal.toReal_div,ENNReal.toReal_natCast]
  unfold repeatCharge
  apply le_trans (add_le_add (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le) le_rfl)) le_rfl)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  unfold limit
  repeat rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast]

/-- In the actual authenticated accepting verifier a candidate of the final
extracted word need only meet the single WHIR target. The challenge, root,
paths and final word are observed on the same permutation. -/
theorem final_batch (P : Nat) (admitted : P+4 ≤ 23) (prog : LeanIsaProgram) (sz : Sizes)
    (ht : sz.τ 5 = P+4) (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate)
    (input : PublicInput) (a b : Four) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words++b.words) = some (verifierLayout prog sz,rate))
    (valid : commitShapeOf (verifierLayout prog sz).stackLog rate = some shape)
    (hl : LayoutBounds (verifierLayout prog sz)) (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (root : KeccakState × Edges → E × E) (tape : KeccakState × Edges → List E)
    (paths : KeccakState × Edges → List (List Opening)) :
    let l := verifierLayout prog sz
    let d := publicInputDigest input
    mean ((WordHistory.drawHeader prog d a b).run []) (fun p =>
      let halves := root p
      let st : VerifierProgramState := ⟨rootSponge p.1 halves.1 halves.2,tape p,paths p,[(digestFromHalves halves,shape)]⟩
      mean ((Compile.run perm (observed (l,rate) d) st).run p.2) (fun z =>
        accepts (wrong prog sz rate (RootWord.extracted z.2 halves shape)) z)) ≤ (2:ℝ≥0∞)⁻¹^158 := by
  let l := verifierLayout prog sz
  let d := publicInputDigest input
  let start := (WordHistory.drawHeader prog d a b).run []
  let st := fun p : KeccakState × Edges =>
    (⟨rootSponge p.1 (root p).1 (root p).2,tape p,paths p,[(digestFromHalves (root p),shape)]⟩ : VerifierProgramState)
  let run := fun p : KeccakState × Edges => (Compile.run perm (observed (l,rate) d) (st p)).run p.2
  let word := fun p : KeccakState × Edges => RootWord.extracted p.2 (root p) shape
  let oldPay := fun p => accepts (wrong prog sz rate (word p))
  let latePay := fun p z => accepts (wrong prog sz rate (RootWord.extracted z.2 (root p) shape)) z
  let drift := fun p (z : End Batch) => Rom.ind (word p ≠ RootWord.extracted z.2 (root p) shape)
  have unit (ev : Batch → Prop) (z : End Batch) : accepts ev z ≤ 1 := by
    rcases z with ⟨_|⟨b,t⟩,log⟩
    · exact zero_le_one
    · exact indE_le_one _
  have old : mean start (fun p => mean (run p) (oldPay p)) ≤
      127*(2:ℝ≥0∞)⁻¹^166 + (2:ℝ≥0∞)⁻¹^161 + (3*repeatCharge limit+(2:ℝ≥0∞)⁻¹^225) := by
    apply WordHistory.after_header_le prog d a b _ _ (fun p => mean_cap _ _ 1 (unit _))
    intro p fr le
    let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (word p)
    apply (mean_le (run p) (fun z _ => split_event prog sz rate (word p) z)).trans
    rw [show mean (run p) (fun z => RingBinding.ended (FinalWord.wrong prog sz rate (word p)) (forget z) + accepts (hidden C) z) = _ from
      (show _ = mean (run p) (fun z => RingBinding.ended (FinalWord.wrong prog sz rate (word p)) (forget z)) + mean (run p) (accepts (hidden C)) by
        simp only [mean,mul_add,tsum_add])]
    apply add_le_add
    · rw [show mean (run p) _ = _ from observed_pay (l,rate) d (st p) p.2 (RingBinding.ended (FinalWord.wrong prog sz rate (word p))),SignedWhir.same_claims]
      exact WhirClaims.root_bound prog sz P ht admitted rate adm (word p) d hl hh low height _ p.2 rfl fr le ⟨fun _ => 0,fun _ => word p,fun _ => false⟩ []
    · exact (suffix_le (l,rate) d (st p) p.2 (hidden C)).trans (from_commitment l d rate adm (word p) hl low height _ p.2 rfl fr le)
  have local_bound (p : KeccakState × Edges) (hp : p ∈ support start) :
      mean (run p) (latePay p) ≤ mean (run p) (oldPay p) + (2:ℝ≥0∞)⁻¹^180 := by
    have move : mean (run p) (drift p) ≤ (2:ℝ≥0∞)⁻¹^180 := by
      rw [show mean (run p) (drift p) = _ from observed_pay (l,rate) d (st p) p.2 (fun z => Rom.ind (word p ≠ RootWord.extracted z.2 (root p) shape))]
      exact RootReplay.suffix_word prog input a b (root p).1 (root p).2 (tape p) (paths p) (l,rate) shape sizes valid p hp
    have split : mean (run p) (latePay p) ≤ mean (run p) (fun z => oldPay p z + drift p z) := by
      apply mean_le
      intro z _
      by_cases same : word p = RootWord.extracted z.2 (root p) shape
      · dsimp only [latePay,oldPay,drift]
        rw [← same,Rom.ind_of_not (not_not_intro rfl),add_zero]
      · change _ ≤ _ + Rom.ind _
        rw [Rom.ind_of same]
        exact (unit _ z).trans le_add_self
    apply split.trans
    simpa only [mean,mul_add,tsum_add] using add_le_add (le_refl (mean (run p) (oldPay p))) move
  apply (mean_le start local_bound).trans
  unfold mean
  simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]
  exact (add_le_add old le_rfl).trans numeric

end AnnexC.GkrTransfer.Pow.WhirBatch
