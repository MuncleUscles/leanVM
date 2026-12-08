import NativeGkrTableStages

namespace AnnexC.GkrTransfer.Pow.PostCommit
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open LeanVM.Wire
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Observe the table statement and Keccak openings in verifier steps 2b–6,
starting immediately after the stack commitment. The out-of-domain sample is
passed over here because it is first used by the final stacked opening. -/
noncomputable def throughKeccak (l : Layout) (input : Digest256) : VerifierProgram Observations := do
  let _ ← readOod l.stackLog
  let bus ← verifyBusBalance computedBytecodeValue l
  stages keccakPhase l bus input

private abbrev fee := oodCost + busCost + (tableCost + 4 + NativeQueryBudget.reductionCost 27)

private theorem before {A B : Type} {p : VerifierProgram A} {k : A → VerifierProgram B}
    (hk : ∀ a, GrindFloor (k a) 36) : GrindFloor (p >>= k) 36 := by
  simpa only [Nat.zero_add] using floor_add (floor_zero p) hk

attribute [local irreducible] readOod verifyBusBalance stages GrindFloor

theorem prefix_cost (l : Layout) (input : Digest256) (hl : LayoutBounds l)
    (height : l.stackLog ≤ Whir.maxLogStack) : VerifierProgram.CostLE 0 (throughKeccak l input) fee := by
  have check : ∀ w p v, VerifierProgram.Costs 0 (computedBytecodeValue w p v) 0 (fun _ => True) :=
    fun _ _ _ => (VerifierProgram.Costs.require (n:=0) _).mono le_rfl (fun _ _ => trivial)
  unfold throughKeccak
  refine VerifierProgram.Costs.seq (costs_readOod _ height) (fun _ _ => ?_) (by unfold fee; omega)
  refine VerifierProgram.Costs.seq (costs_verifyBusBalance_le _ check hl) (fun bus _ => ?_) (by unfold fee; omega)
  exact (Table.stages_cost l bus input hl).mono (by change tableCost+4+NativeQueryBudget.reductionCost 27 ≤ _; unfold fee; omega) (fun _ _ => trivial)

private theorem expect_cap {A : Type} (p : VerifierProgram A) (S : Strategy) (h : List Ev)
    (pay : A → List Ev → ℝ≥0∞) (b : ℝ≥0∞) (cap : ∀ a hist, pay a hist ≤ b) :
    expect S p h pay ≤ b := by
  induction p generalizing h with
  | ret a => exact cap _ _
  | fail => exact zero_le
  | sample k ih => exact avgE_le_of_le (fun x => ih x _)
  | read k ih => exact ih _ _
  | grind bits k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [expect,evaluate]
    cases answer h i ps <;> first | exact zero_le | exact ih _ _

/-- Transfer a joint bound on the actual table statement from the boundary
after the stack commitment, through the OOD, bus and table transcripts. -/
theorem transfer (l : Layout) (input : Digest256) (hl : LayoutBounds l)
    (low : l.stackLog ≠ 0) (height : l.stackLog ≤ Whir.maxLogStack)
    (event : Observations → Prop)
    (single : ∀ bus : BusResult, opKeccak < bus.forms.length → ∀ (T : Strategy) hist,
      expect T (stages keccakPhase l bus input) hist (fun z _ => indE (event z)) ≤ 1513 / (2:ℝ≥0∞)^128)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (S : Strategy) (h : List Ev) :
    real (fun z _ => indE (event z)) (throughKeccak l input) s log ≤ (2:ℝ≥0∞)⁻¹ ^ 153 := by
  have moves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) (throughKeccak l input) :=
    Moves.seq' (moves_readOod_le (by decide) low) fun _ _ =>
      Moves.seq' (moves_verifyBusBalance moves_computedBytecodeValue l) fun bus _ => Table.stages_moves l bus input
  have scalar : NoOpen (throughKeccak l input) := NoOpen.bind (noOpen_readOod _) fun _ =>
    NoOpen.bind (noOpen_verifyBusBalance _) fun bus => Table.stages_scalar l bus input
  have floor : GrindFloor (throughKeccak l input) 36 := before (p:=readOod l.stackLog) fun _ =>
    before (p:=verifyBusBalance computedBytecodeValue l) fun bus => Table.stages_floor l bus input
  apply Mirror.of_interactive _ moves scalar fee (prefix_cost l input hl height) (by decide) floor _
    (fun _ => indE_le_one _) _ s log ground fresh length S h
  intro T hist
  simp only [throughKeccak,VerifierProgram.bind_eq,expect_bind]
  apply expect_cap
  intro _ afterOod
  exact bus_forms _ _ T afterOod _ _ (fun bus trace hf => single bus hf T trace)

theorem padded_digest (P : Nat) (admitted : P+4 ≤ 23) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (l : Layout) (input : Digest256) (hl : LayoutBounds l)
    (hh : l.tableLogHeights[opKeccak]? = some (P+4)) (low : l.stackLog ≠ 0) (height : l.stackLog ≤ Whir.maxLogStack)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (S : Strategy) (h : List Ev) :
    real (fun z _ => indE (openings (P+4) col z.2 ∧ z.1.2 = reported (P+4) out z.1.1))
      (throughKeccak l input) s log ≤ (2:ℝ≥0∞)⁻¹ ^ 153 := by
  apply transfer l input hl low height _ _ s log ground fresh length S h
  intro bus hf T hist
  apply (native_digest P col out path replay wrong l bus input hh hf T hist).trans
  apply ENNReal.div_le_div_right
  exact_mod_cast (show 25*(P+4)+938 ≤ 1513 by omega)

/-- Retain exactly the data consumed by ring switching and the final stacked
opening. Projecting away those data gives the bounded program. -/
noncomputable def withClaims (l : Layout) (input : Digest256) :
    VerifierProgram (StackClaim × List ColumnClaim × Observations) := do
  let ood ← readOod l.stackLog
  let bus ← verifyBusBalance computedBytecodeValue l
  let evs ← tablePhase l bus
  let pub ← publicInputPhase l input
  let r ← keccakPhase l evs
  return (ood,bus.claims ++ tableColumnClaims evs ++ pub ++ r.1,instanceClaim evs,r)

theorem projection (l : Layout) (input : Digest256) :
    (withClaims l input).bind (fun z => .ret z.2.2) = throughKeccak l input := by
  simp only [withClaims,throughKeccak,stages,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

/-- Splicing the original ring switch and WHIR continuation onto this prefix
recovers the exact pinned verifier AST, including sizes and commitment. -/
theorem verifier_factorization (code : List K) (input : Digest256) :
    verifyExecution computedBytecodeValue code input =
      ((readAnnouncedSizes code).bind fun lr =>
        (commitStack lr.1.stackLog lr.2).bind fun _ =>
        (withClaims lr.1 input).bind fun z =>
        (ringSwitch z.2.2.2.2.1 z.2.2.2.2.2).bind fun tw =>
          verifyStackedOpening lr.1.stackLog lr.2 (ringSwitchClaim lr.1 tw.1 tw.2 ::
            z.2.1.filterMap (·.onStack lr.1) ++ [z.1])) := by
  simp only [verifyExecution,withClaims,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

end AnnexC.GkrTransfer.Pow.PostCommit
