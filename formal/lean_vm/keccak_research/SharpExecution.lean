import ExactZero
import DerivedDigest
import OpeningReduction
import OpeningStrategy

namespace AnnexC.SharpExecution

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
      ExactZero.loss (P+4) + errE (24*(P+4)+938) := by
  rw [table_phase_eq]
  apply TablePoint.execution_bound P (fun z => openings (P+4) col z.2 ∧
    ¬ PublicStatement.holds (P+4) col z.1.1 z.1.2) check code input W hist
  intro layout bus hh hf fresh
  exact TablePoint.stages_with_zero_test P col layout bus input hh hf W.decoded fresh _
    (PublicStatement.statement_discrepancy _ _) _ (fun δ hn => ExactZero.zero_test δ (P+4) (P+4) [] (by simp) hn)
    (OpeningStrategy.input_budget P col)


open LeanVM LeanVM.Protocol.LeanIsa

/-- Apply the exact native middle comparison to every padded replay on the same
candidate stack, including the actual derived output columns and public digest. -/
theorem any_wrong_digest (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (height : s.τ 5 = P+4) (rest : List (Option E))
    (input : PublicInput)
    (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) (qkOf (verifierLayout prog s) q) z.2.2 ∧
        DerivedDigest.wrongReplay prog s q))
      (TablePoint.observedExecution (tablePhase rest) computedBytecodeValue (bytecodeWords prog) (publicInputDigest input)) hist ≤
      ExactZero.loss (P+4) + errE (24*(P+4)+938) := by
  apply le_trans _ (equations P (qkOf (verifierLayout prog s) q) rest computedBytecodeValue (bytecodeWords prog) (publicInputDigest input) W hist)
  apply DerivedDigest.raw_mono
  intro z _
  apply indE_mono
  rintro ⟨hz,opened,bad⟩
  refine ⟨hz,opened,fun claims => ?_⟩
  exact DerivedDigest.invalid_of_wrong_replay prog s q bad (height.symm ▸ claims.2)

end AnnexC.SharpExecution
