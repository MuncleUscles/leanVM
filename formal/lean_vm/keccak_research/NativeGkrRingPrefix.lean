import NativeGkrRingBinding

namespace AnnexC.GkrTransfer.Pow.RingPrefix
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakGkr LeanVM.Wire
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev RingValue := E × (List E → E)
abbrev Seen := Observations × RingValue

/-- The sublist of the actual WHIR statement contributed by Keccak and ring switching. -/
def keccakClaims (layout : Layout) (r : Result) (tw : RingValue) : List Verifier.StackClaim :=
  ringSwitchClaim layout tw.1 tw.2 :: r.1.filterMap (·.onStack layout)

theorem subclaims (layout : Layout) (r : Result) (tw : RingValue) (prior : List ColumnClaim)
    (ood : Verifier.StackClaim) (c : Verifier.StackClaim) (mem : c ∈ keccakClaims layout r tw) :
    c ∈ WhirOpening.claims layout prior ood r tw := by
  simp only [keccakClaims,WhirOpening.claims,List.mem_cons,List.mem_append,List.mem_filterMap] at mem ⊢
  rcases mem with eq | ⟨col,h,found⟩
  · exact Or.inl (Or.inl eq)
  · exact Or.inl (Or.inr ⟨col,Or.inr h,found⟩)

private theorem col_true (prog : LeanIsaProgram) (sz : Sizes) (q : Column (verifierLayout prog sz).stackLog)
    (r : Result) (tw : RingValue) (shape : ∀ c ∈ r.1, c.column = qkeccak ∧ c.point.length = sz.τ 5+6)
    (fits : RingOpening.allHold q (keccakClaims (verifierLayout prog sz) r tw)) :
    ∀ c ∈ r.1, colTrue (sz.τ 5) (qkOf (verifierLayout prog sz) q) c := by
  let layout := verifierLayout prog sz
  let ring := ringSwitchClaim layout tw.1 tw.2
  apply RingBinding.columns_of_stack prog sz q [] ring r tw shape
  intro c hc
  change c ∈ (ring :: r.1.filterMap (fun x : ColumnClaim => x.onStack layout)) ++ [ring] at hc
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hc
  rcases hc with (first | placed) | last
  · exact fits _ (List.mem_cons.mpr (Or.inl first))
  · exact fits _ (List.mem_cons_of_mem _ placed)
  · exact fits _ (List.mem_cons.mpr (Or.inl last))

noncomputable def ring (z : Observations) : VerifierProgram Seen := do
  let tw ← ringSwitch z.2.2.1 z.2.2.2
  return (z,tw)

noncomputable def throughRing (layout : Layout) (d : Digest256) : VerifierProgram Seen :=
  (PostCommit.throughKeccak layout d).bind ring

private theorem split_expect {A : Type} (p : VerifierProgram A) (T : Strategy) (hist : List Ev)
    (e f g : A → List Ev → ℝ≥0∞) (le : ∀ x t, e x t ≤ f x t + g x t) :
    expect T p hist e ≤ expect T p hist f + expect T p hist g := by
  induction p generalizing hist with
  | ret a => exact le _ _
  | fail => simp [expect,evaluate]
  | read k ih => exact ih _ _
  | grind b k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query ix pts k ih =>
    simp only [expect,evaluate]
    cases answer hist ix pts <;> first | exact zero_le | exact ih _ _
  | sample k ih =>
    change avgE (fun c => expect T (k c) (hist++[.sample c]) e) ≤ avgE (fun c => expect T (k c) (hist++[.sample c]) f) + avgE (fun c => expect T (k c) (hist++[.sample c]) g)
    calc
      _ ≤ avgE (fun c => expect T (k c) (hist++[Ev.sample c]) f + expect T (k c) (hist++[Ev.sample c]) g) :=
        avgE_mono (fun (c : E) => ih c (hist++[Ev.sample c]))
      _ = _ := by simp [avgE,Finset.sum_add_distrib,mul_add]

private theorem uniform_constant (n : Nat) (b : ℝ≥0∞) : TablePoint.uniform n (fun _ => b) ≤ b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact avgE_le_of_le fun _ => ih

/-- Only honest shape facts are needed about the actual Keccak return. False column
claims cannot all occur on the candidate. A false slice vector costs two roots. -/
private theorem at_ring (prog : LeanIsaProgram) (sz : Sizes) (q : Column (verifierLayout prog sz).stackLog)
    (P : Nat) (ht : sz.τ 5 = P+4) (inst out : List E) (dim : inst.length = P+4)
    (l : List Ev) (r : Result) (returned : (verifyKeccak (P+4) inst out).after l = some (.ret r))
    (T : Strategy) (h : List Ev) :
    expect T (ringSwitch r.2.1 r.2.2) h (fun tw _ => indE
      (RingOpening.allHold q (keccakClaims (verifierLayout prog sz) r tw) ∧ ¬openings (P+4) (qkOf (verifierLayout prog sz) q) r)) ≤ errE 2 := by
  let layout := verifierLayout prog sz
  let col := qkOf layout q
  have points : ∀ c ∈ r.1, c.column = qkeccak ∧ c.point.length = sz.τ 5+6 := by
    simpa only [dim,ht] using (retOK_verifyKeccak (P+4) inst out l r returned)
  have lengths : r.2.1.length = sz.τ 5+6 ∧ r.2.2.length = 64 := by
    simpa only [dim,ht] using (retOK_verifyKeccak_point (P+4) inst out (by omega) dim l r returned)
  by_cases slices : slicesTrue (sz.τ 5) col r.2.1 r.2.2
  · apply (RingOpening.cap _ T h _ 0 ?_).trans zero_le
    intro tw _; apply (indE_of_not _).le
    rintro ⟨fits,bad⟩
    exact bad (ht ▸ (show openings (sz.τ 5) col r from ⟨col_true prog sz q r tw points fits,slices⟩))
  · apply le_trans _ (RingOpening.false_slices prog sz q _ _ lengths.1 lengths.2 slices T h)
    apply le_trans (RingOpening.expect_shift _ _ _ _ _ 0 ?_) (le_of_eq (add_zero _))
    intro _ tw _ _; rw [add_zero]
    exact indE_mono fun yes => yes.1 _ List.mem_cons_self

private def fits (layout : Layout) (q : Column layout.stackLog) (z : Seen) :=
  RingOpening.allHold q (keccakClaims layout z.1.2 z.2)

/-- The actual table sumcheck supplies the instance point at the declared height. -/
theorem stage_error (prog : LeanIsaProgram) (sz : Sizes) (q : Column (verifierLayout prog sz).stackLog)
    (P : Nat) (ht : sz.τ 5 = P+4) (admitted : P+4 ≤ 23) (bus : BusResult) (d : Digest256)
    (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4)) (hf : opKeccak < bus.forms.length)
    (T : Strategy) (hist : List Ev) :
    let layout := verifierLayout prog sz
    let stage := stages keccakPhase layout bus d
    expect T (stage.bind ring) hist (fun z _ => indE (fits layout q z ∧ DerivedDigest.wrongReplay prog sz q)) ≤
      1515/(2:ℝ≥0∞)^128 := by
  classical
  dsimp only
  let layout := verifierLayout prog sz
  let col := qkOf layout q
  let stage := stages keccakPhase layout bus d
  let honest := fun z : Observations => openings (P+4) col z.2
  let good := fun z : Observations => honest z ∧ ¬PublicStatement.holds (P+4) col z.1.1 z.1.2
  let miss := fun z : Observations => fun t : List Ev => expect T (ring z) t (fun w _ => indE (fits layout q w ∧ ¬honest w.1))
  have dishonest : expect T stage hist miss ≤ errE 2 := by
    simp only [stage,stages,VerifierProgram.bind_eq,VerifierProgram.pure_eq,expect_bind]
    apply le_trans (TablePoint.marginal layout bus hh hf T hist _ (fun _ => errE 2) ?_) (uniform_constant _ _)
    intro evs before len
    apply RingOpening.cap; intro _ entered
    let pt := (instanceClaim evs).1
    let ys := (instanceClaim evs).2
    have height : layout.tableLogHeights[opKeccak]? = some (P+4) := hh
    have phase : keccakPhase layout evs = verifyKeccak (P+4) pt ys := by
      simp only [keccakPhase,pt,ys,instanceClaim,List.getD_eq_getElem?_getD,height,Option.getD_some]
    rw [phase]
    apply le_trans (RingOpening.expect_shift _ T entered _ (fun _ _ => 0) (errE 2) ?_) (by simp only [expect_zero,zero_add]; rfl)
    intro l r e t
    simp only [miss,ring,VerifierProgram.bind_eq,VerifierProgram.pure_eq,expect_bind,expect,evaluate,zero_add]
    exact at_ring prog sz q P ht pt ys len l r e T t
  have correct := native_equations P col layout bus d hh hf T hist
  rw [expect_bind]
  apply le_trans (split_expect stage T hist _ (fun z _ => indE (good z)) miss ?_) ((add_le_add correct dishonest).trans ?_)
  · intro z t
    by_cases op : honest z
    · by_cases bad : DerivedDigest.wrongReplay prog sz q
      · have fail : ¬PublicStatement.holds (P+4) col z.1.1 z.1.2 := fun yes => DerivedDigest.invalid_of_wrong_replay prog sz q bad (ht.symm ▸ yes.2)
        rw [indE_of (show good z from ⟨op,fail⟩)]
        exact (RingOpening.cap _ T t _ 1 (fun _ _ => indE_le_one _)).trans le_self_add
      · exact (RingOpening.cap _ T t _ 0 (fun _ _ => (indE_of_not (fun yes => bad yes.2)).le)).trans zero_le
    · apply le_trans _ (le_add_self : miss z t ≤ _ + miss z t)
      simp only [miss,ring,VerifierProgram.bind_eq,VerifierProgram.pure_eq,expect_bind]
      apply le_trans (RingOpening.expect_shift _ T t _ _ 0 ?_) (le_of_eq (add_zero _))
      intro _ tw _ _; rw [add_zero]
      exact indE_mono fun yes => ⟨yes.1,op⟩
  · simp only [errE,card_E,Nat.cast_pow,Nat.cast_ofNat]
    simp only [div_eq_mul_inv,← add_mul]
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast (show 25*(P+4)+938+2 ≤ 1515 by omega)

private abbrev preCost := oodCost + busCost + (tableCost + 4 + NativeQueryBudget.reductionCost 27)

/-- The nonce in ring switching follows the twelve product-test nonces on
every returning path from the commitment. No fresh oracle is inserted. -/
theorem floor (layout : Layout) (d : Digest256) : GrindFloor (throughRing layout d) 49 := by
  have start : GrindFloor (PostCommit.throughKeccak layout d) 36 := by
    unfold PostCommit.throughKeccak
    apply (show ∀ {A B : Type} {p : VerifierProgram A} {k : A → VerifierProgram B},
      (∀ a, GrindFloor (k a) 36) → GrindFloor (p >>= k) 36 from
      fun {A B p k} K => by simpa only [Nat.zero_add] using floor_add (floor_zero p) K)
    intro _
    simpa only [Nat.zero_add] using floor_add (floor_zero (verifyBusBalance computedBytecodeValue layout)) (fun bus => Table.stages_floor layout bus d)
  exact floor_add start (fun z => by
    simpa only [ring,VerifierProgram.bind_eq,VerifierProgram.pure_eq,Nat.add_zero] using
      floor_add (RingBinding.ring_floor z.2.2.1 z.2.2.2) (fun tw => floor_zero (.ret (z,tw))))

/-- Full verifier prefix on the shared permutation up to production of the
Keccak and ring claims sent to WHIR. All of those stack claims must hold for
the fixed candidate. Its two underlying Keccak openings can be arbitrary. -/
theorem from_commitment (prog : LeanIsaProgram) (sz : Sizes) (q : Column (verifierLayout prog sz).stackLog)
    (P : Nat) (ht : sz.τ 5 = P+4) (admitted : P+4 ≤ 23) (d : Digest256)
    (hl : LayoutBounds (verifierLayout prog sz)) (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128) (S : Strategy) (h : List Ev) :
    let layout := verifierLayout prog sz
    real (fun z _ => indE (RingOpening.allHold q (keccakClaims layout z.1.2 z.2) ∧ DerivedDigest.wrongReplay prog sz q))
      (throughRing layout d) s log ≤ (2:ℝ≥0∞)⁻¹^166 := by
  dsimp only
  let layout := verifierLayout prog sz
  let pay := fun z : Seen => indE (fits layout q z ∧ DerivedDigest.wrongReplay prog sz q)
  have prefixMoves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) (PostCommit.throughKeccak layout d) :=
    Moves.seq' (moves_readOod_le (by decide) low) fun _ _ => Moves.seq' (moves_verifyBusBalance moves_computedBytecodeValue layout) fun bus _ => Table.stages_moves layout bus d
  have prefixScalar : NoOpen (PostCommit.throughKeccak layout d) := NoOpen.bind (noOpen_readOod _) fun _ =>
    NoOpen.bind (noOpen_verifyBusBalance _) fun bus => Table.stages_scalar layout bus d
  have mv : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) (throughRing layout d) :=
    Moves.seq' prefixMoves fun z _ => Moves.seq' (moves_ringSwitch z.2.2.1 z.2.2.2) fun _ _ => Moves.pure trivial
  have only : NoOpen (throughRing layout d) := NoOpen.bind prefixScalar fun z => NoOpen.bind (noOpen_ringSwitch _ _) fun _ => noOpen_ret _
  have cost : VerifierProgram.CostLE 0 (throughRing layout d) (preCost+ringCost) := by
    refine VerifierProgram.Costs.seq (PostCommit.prefix_cost layout d hl height) (fun z _ => ?_) (by change preCost ≤ preCost+ringCost; omega)
    change VerifierProgram.CostLE 0 (ring z) (preCost+ringCost-preCost)
    rw [Nat.add_sub_cancel_left]
    exact VerifierProgram.Costs.seq (costs_ringSwitch _ _) (fun _ _ => trivial) le_rfl
  have main := Mirror.scaled (throughRing layout d) mv only (preCost+ringCost) 49 cost (by decide) (floor layout d)
    pay (fun _ => indE_le_one _) (1515/(2:ℝ≥0∞)^128) (by
      intro T hist
      simp only [throughRing,PostCommit.throughKeccak,VerifierProgram.bind_eq,VerifierProgram.bind_assoc,expect_bind]
      apply RingOpening.cap; intro _ post
      exact bus_forms _ _ T post _ _ (fun bus trace hf => by
        simpa only [expect_bind] using stage_error prog sz q P ht admitted bus d hh hf T trace)) s log ground fresh length S h
  apply main.trans
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_div]

end AnnexC.GkrTransfer.Pow.RingPrefix
