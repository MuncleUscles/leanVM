import PortableConformance
import TablePoint

namespace AnnexC.OpeningReduction

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open AnnexC.Interactive AnnexC.VerifierBound
open scoped ENNReal

/-- Continuations of the native length-indexed reader need only agree on lists
which the reader can return. No well-formedness assumption on a prover is used. -/
private theorem read_congr {α : Type} (n : Nat) (f g : List E → VerifierProgram α)
    (agree : ∀ xs, xs.length = n → f xs = g xs) :
    (VerifierProgram.readScalars n).bind f = (VerifierProgram.readScalars n).bind g := by
  induction n generalizing f g with
  | zero => exact agree [] rfl
  | succ n ih =>
    simp only [VerifierProgram.readScalars,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
      VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
    apply congrArg VerifierProgram.readScalar.bind
    funext x
    exact ih _ _ (fun xs hx => agree (x::xs) (by simp [hx]))

/-- Native input-opening phase, replacing just the last arithmetic guard by the
certified scalar-tape decoder. The parameter rest is arbitrary and can contain
scalar reads and other events belonging to the enclosing verifier. -/
def inputWithDecoder (rest : List (Option E)) (h : Nat) (claim : KeccakClaim) (outputs : List ColumnClaim) :
    VerifierProgram (List ColumnClaim × List E × List E) := do
  let y ← sumcheck claim.value 3 (List.replicate 4 none)
  let x ← keccakOpen h claim 0 keccakSegments y.2
  let slices ← VerifierProgram.readScalars kBits
  VerifierProgram.require (AnnexCTranscript.decodeOpening (multilinearEval claim.mu y.1) x.2.1 x.2.2
    (slices.map some ++ rest) = some (slices,rest))
  return (outputs,y.1 ++ claim.point.take (h-4) ++ x.1,slices)

theorem input_eq (rest : List (Option E)) (h : Nat) (claim : KeccakClaim) (outputs : List ColumnClaim) :
    inputWithDecoder rest h claim outputs = inputTail h claim outputs := by
  simp only [inputWithDecoder,inputTail,VerifierProgram.bind_eq,VerifierProgram.pure_eq]
  apply congrArg (sumcheck claim.value 3 (List.replicate 4 none)).bind
  funext y
  apply congrArg (keccakOpen h claim 0 keccakSegments y.2).bind
  funext x
  apply read_congr
  intro xs hxs
  have guard := AnnexCTranscript.decode_opening_iff (multilinearEval claim.mu y.1) x.2.1 x.2.2
    (xs.map some ++ rest) rest xs
  have width : xs.length = 64 := hxs
  simp only [width,true_and] at guard
  simp only [VerifierProgram.require]
  by_cases ok : multilinearEval claim.mu y.1 * dot x.2.1 xs = x.2.2
  · have yes := guard.mpr ok
    simp only [ite_eq_left yes,ite_eq_left ok]
  · have no := fun contra => ok (guard.mp contra)
    simp only [ite_eq_right no,ite_eq_right ok]

/-- At every native return site before the input opening, resume with the
decoder-based phase. The preceding operations are the ones in gkrProg at the pin. -/
def fullWithDecoder (rest : List (Option E)) (h : Nat) (inst output : List E) :
    VerifierProgram Result := do
  let segment ← VerifierProgram.sampleChallenges keccakSegmentBits
  let lanes ← VerifierProgram.sampleChallenges keccakLaneBits
  let committed ← VerifierProgram.readScalar
  let start := firstClaim inst segment lanes output committed
  let claim ← keccakLayers h (List.range keccakDepth) start
  let x ← keccakOpen h start 1 (keccakSegments-1) committed
  let word ← VerifierProgram.readScalar
  VerifierProgram.require (x.2.1.headD 0 * word = x.2.2)
  inputWithDecoder rest h claim [⟨qkeccak,inst ++ x.1,word⟩]

theorem full_eq (rest : List (Option E)) (h : Nat) (inst output : List E) :
    fullWithDecoder rest h inst output = verifyKeccak h inst output := by
  rw [verifyKeccak_eq]
  simp only [fullWithDecoder,gkrProg,input_eq]

/-- With the candidate column fixed and both returned openings truthful, the
bound applies to every adaptive prover, every prior transcript and every
possible tape suffix. The incoming table point is fixed in this statement. -/
theorem conditional_soundness (P : Nat) (col : Nat → K) (inst output : List E)
    (hi : inst.length = P+4) (ho : output.length = 25) (rest : List (Option E))
    (S : Strategy) (history : List Ev)
    (bad : ¬ (outClaimsTrueMid (P+4) col inst output ∧ midAgree (P+4) col inst)) :
    expect S (fullWithDecoder rest (P+4) inst output) history
      (fun r _ => indE (openings (P+4) col r)) ≤ errE (24*(P+4)+938) := by
  rw [full_eq]
  exact (verifier_budget P col inst output hi ho).probability S history bad

/-- Use the point and the 25 evaluations read by the actual table prover. -/
def tablePhase (rest : List (Option E)) (layout : Layout) (evaluations : TablePoint.EvalRows) :
    VerifierProgram Result :=
  let (point,values) := evaluations.getD opKeccak ([],[])
  fullWithDecoder rest (layout.tableLogHeights.getD opKeccak 0) point
    ((List.range 25).map fun lane => values.getD (keccakOut+lane) 0)

theorem table_phase_eq (rest : List (Option E)) : tablePhase rest = Substitution.phase := by
  funext layout evals
  rw [Substitution.phase_eq]
  simp only [tablePhase,keccakPhase,full_eq]

/-- Erasing the recorded height and both opening results recovers the pinned
seven-phase execution program for every possible continuation tape. -/
theorem forget_eq (rest : List (Option E)) (check : List K → List E → E → VerifierProgram Unit)
    (code : List K) (input : Digest256) :
    (TablePoint.observedExecution (tablePhase rest) check code input).bind
      (fun _ => .ret ()) = verifyExecution check code input := by
  rw [table_phase_eq,TablePoint.forget_eq]

/-- The probability includes the table sumcheck that selects the point and
the real openings. It is the mass of returning with a false public equation
and both openings truthful for one fixed column. -/
theorem equations (P : Nat) (col : Nat → K) (rest : List (Option E))
    (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256)
    (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) col z.2.2 ∧
        ¬ PublicStatement.holds (P+4) col z.2.1.1 z.2.1.2))
      (TablePoint.observedExecution (tablePhase rest) check code input) hist ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  rw [table_phase_eq]
  exact TablePoint.execution_equations P col check code input W hist

/-- The padded-message case uses the executable Keccak replay on the selected
table rows together with the point and lanes provided by the table phase. -/
theorem padded_digest (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (Native.row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (rest : List (Option E))
    (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256)
    (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) col z.2.2 ∧
        z.2.1.2 = Native.reported (P+4) out z.2.1.1))
      (TablePoint.observedExecution (tablePhase rest) check code input) hist ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  rw [table_phase_eq]
  exact TablePoint.execution_digest P col out path replay wrong check code input W hist

end AnnexC.OpeningReduction
