import NativeGkrTableContract

namespace AnnexC.GkrTransfer.Pow.Table
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Verifier.Claims LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open LeanVM.Wire
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private abbrev ShortRows (rows : EvalRows) := ∀ row ∈ rows, row.1.length ≤ 30

private theorem terms_short (cP fP point : List E) :
    ∀ (rows : List (Table × Nat × List Form × E)) (cursor : Nat) (final : E),
      (∀ r ∈ rows, r.2.1 ≤ 30) →
      AllRet (tableTerms cP fP point rows cursor final) (fun r => ShortRows r.2)
  | [], _, _, _ => .ret (by simp [ShortRows])
  | (tbl,height,forms,weight)::rs, cursor, final, heights => by
    unfold tableTerms
    simp only [VerifierProgram.bind_eq,VerifierProgram.pure_eq]
    refine AllRet.bind (fun vals _ => ?_) _ (allRet_true _)
    refine AllRet.bind (fun r hr => ?_) _ (terms_short cP fP point rs _ _ (by
      intro x hx; exact heights x (List.mem_cons_of_mem _ hx)))
    obtain ⟨_,out⟩ := r
    refine .ret ?_
    intro row mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (List.length_take_le _ _).trans (heights _ (List.mem_cons_self ..))
    · exact hr row rest

private theorem sum_short (hs : List Nat) (forms : List (List Form)) (cP fP eqPt : List E)
    (target : E) (hh : ∀ h ∈ hs, h ≤ 30) :
    AllRet (tableSumcheck hs forms cP fP eqPt target) ShortRows := by
  unfold tableSumcheck
  simp only [VerifierProgram.bind_eq,VerifierProgram.pure_eq]
  refine AllRet.bind (fun r _ => ?_) _ (allRet_true _)
  obtain ⟨chs,cl⟩ := r
  refine AllRet.bind (fun r hr => ?_) _ (terms_short cP fP _ _ _ _ (by
    intro x hx; exact hh _ (List.of_mem_zip (List.of_mem_zip hx).2).1))
  obtain ⟨_,rows⟩ := r
  exact AllRet.bind (fun _ _ => .ret hr) _ (allRet_true _)

private theorem table_short (l : Layout) (bus : BusResult) (hl : LayoutBounds l) :
    AllRet (tablePhase l bus) ShortRows := by
  unfold tablePhase
  simp only [VerifierProgram.bind_eq]
  exact AllRet.bind (fun _ _ => AllRet.bind (fun _ _ => sum_short _ _ _ _ _ _ hl.heights_le)
    _ (allRet_true _)) _ (allRet_true _)

private theorem cost_post {A : Type} {P Q : A → Prop} {p : VerifierProgram A}
    (post : AllRet p P) {height n : Nat} (cost : VerifierProgram.Costs height p n Q) :
    VerifierProgram.Costs height p n P := by
  induction post generalizing n with
  | ret hp => exact hp
  | fail => trivial
  | read _ ih | sample _ ih | query _ ih => exact ⟨cost.1,fun x => ih x (cost.2 x)⟩
  | grind _ ih => exact ⟨cost.1,ih cost.2⟩
  | commit _ ih => exact ⟨cost.1,cost.2.1,ih cost.2.2⟩

private theorem keccak_point_short {rows : EvalRows} (hs : ShortRows rows) :
    (rows.getD opKeccak ([],[])).1.length ≤ 30 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : rows[opKeccak]? with
  | none => decide
  | some x => exact hs _ (List.mem_of_getElem? h)

private theorem no_open_prefix {A B : Type} (p : VerifierProgram A) (f : A → VerifierProgram B)
    (h : NoOpenA (p.bind f)) : NoOpenA p := by
  induction p with
  | ret | fail => trivial
  | grind _ _ ih => exact ih h
  | read _ ih | sample _ ih | query _ _ _ ih => first | exact fun x => ih x (h x) | exact h
  | commit => exact h

attribute [local irreducible] tablePhase tablePhaseClaims keccakPhase GrindFloor WithGrind

theorem stages_scalar (l : Layout) (bus : BusResult) (input : Digest256) :
    NoOpen (stages keccakPhase l bus input) := by
  have mapped := noOpen_tablePhase l bus
  rw [Claims.tablePhaseClaims_eq] at mapped
  have tbl := (noOpen_iff _).2 (no_open_prefix _ _ ((noOpen_iff _).1 mapped))
  unfold stages
  apply NoOpen.bind tbl
  intro rows
  apply NoOpen.bind (noOpen_publicInputPhase _ _)
  intro _
  exact NoOpen.bind (by unfold keccakPhase; exact noOpen_verifyKeccak _ _ _) fun _ => noOpen_ret _

theorem stages_moves (l : Layout) (bus : BusResult) (input : Digest256) :
    Moves (· ≤ 64) False (fun _ => True) (fun _ => False) (stages keccakPhase l bus input) := by
  unfold stages
  exact Moves.seq' (moves_tablePhase l bus) fun rows _ =>
    Moves.seq' (moves_publicInputPhase l input) fun _ _ =>
      Moves.seq' (moves_keccakPhase l rows) fun _ _ => Moves.pure trivial

private abbrev budget := tableCost + 4 + NativeQueryBudget.reductionCost 27

theorem stages_cost (l : Layout) (bus : BusResult) (input : Digest256) (hl : LayoutBounds l)
    : VerifierProgram.CostLE 0 (stages keccakPhase l bus input) budget := by
  unfold stages
  -- Only forms, totals and the point are read by this phase. Its incoming
  -- list of claims is carried separately by verifyExecution.
  let bare : BusResult := { bus with claims := [] }
  have empty : ClaimsShort bare.claims := by simp [ClaimsShort,bare]
  have tbl := cost_post (table_short l bare hl) (table_cost hl bare empty 0)
  have same : tablePhase l bare = tablePhase l bus := by unfold tablePhase; rfl
  rw [same] at tbl
  refine VerifierProgram.Costs.seq tbl (fun rows short => ?_) (by unfold budget; omega)
  refine VerifierProgram.Costs.seq (costs_publicInputPhase l input) (fun _ _ => ?_) (by unfold budget; omega)
  have fee : VerifierProgram.CostLE 0 (keccakPhase l rows) (NativeQueryBudget.reductionCost 27) := by
    unfold keccakPhase
    exact NativeQueryBudget.verifyReduction _ _ _ (keccak_point_short short)
  exact VerifierProgram.Costs.seq fee (fun _ _ => trivial) (by unfold budget; omega)

/-- On one sponge and tape, take the instance point and evaluations from the real
table phase and process the intervening public-input check. The fixed path and
column reconstruct a message with an incorrect padded Ethereum digest. -/
theorem compiled_table_digest (P : Nat) (admitted : P+4 ≤ 23) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (l : Layout) (bus : BusResult) (input : Digest256)
    (hl : LayoutBounds l) (hh : l.tableLogHeights[opKeccak]? = some (P+4))
    (hf : opKeccak < bus.forms.length) (s : VerifierProgramState) (log : Edges)
    (ground : s.sponge.ground = none) (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (S : Strategy) (h : List Ev) :
    real (fun z _ => indE (openings (P+4) col z.2 ∧ z.1.2 = reported (P+4) out z.1.1))
      (stages keccakPhase l bus input) s log ≤ (2:ℝ≥0∞)⁻¹ ^ 153 := by
  apply Mirror.of_interactive _ (stages_moves l bus input) (stages_scalar l bus input)
    budget (stages_cost l bus input hl) (by decide) (stages_floor l bus input) _ (fun _ => indE_le_one _)
    _ s log ground fresh length S h
  intro T hist
  apply (native_digest P col out path replay wrong l bus input hh hf T hist).trans
  apply ENNReal.div_le_div_right
  exact_mod_cast (show 25*(P+4)+938 ≤ 1513 by omega)

/-- The same real transcript bounds failure of either Annex C public equation
while both native openings are true for the fixed column. -/
theorem compiled_table_equations (P : Nat) (admitted : P+4 ≤ 23) (col : Nat → K)
    (l : Layout) (bus : BusResult) (input : Digest256) (hl : LayoutBounds l)
    (hh : l.tableLogHeights[opKeccak]? = some (P+4)) (hf : opKeccak < bus.forms.length)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (S : Strategy) (h : List Ev) :
    real (fun z _ => indE (openings (P+4) col z.2 ∧ ¬ PublicStatement.holds (P+4) col z.1.1 z.1.2))
      (stages keccakPhase l bus input) s log ≤ (2:ℝ≥0∞)⁻¹ ^ 153 := by
  apply Mirror.of_interactive _ (stages_moves l bus input) (stages_scalar l bus input)
    budget (stages_cost l bus input hl) (by decide) (stages_floor l bus input) _ (fun _ => indE_le_one _)
    _ s log ground fresh length S h
  intro T hist
  apply (native_equations P col l bus input hh hf T hist).trans
  apply ENNReal.div_le_div_right
  exact_mod_cast (show 25*(P+4)+938 ≤ 1513 by omega)

end AnnexC.GkrTransfer.Pow.Table
