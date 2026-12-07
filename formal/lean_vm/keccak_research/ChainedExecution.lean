import OpeningReduction
import OpeningStrategy

namespace AnnexC.ChainedExecution

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open AnnexC.VerifierBound AnnexC.OpeningReduction
open scoped ENNReal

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
  exact TablePoint.execution_equations P col check code input W hist (OpeningStrategy.input_budget P col)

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
  exact TablePoint.execution_digest P col out path replay wrong check code input W hist (OpeningStrategy.input_budget P col)

end AnnexC.ChainedExecution
