import ChainedExecution
import LeanVM.Protocol.EndToEnd.Front.KeccakBridge

namespace AnnexC.DerivedDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open AnnexC.VerifierBound AnnexC.OpeningReduction
open scoped ENNReal

/-- Input cells and derived output-lane columns in a single upstream candidate stack. -/
def stackRow (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (x : Fin (2 ^ s.τ 5)) : Trace.Row :=
  ((keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
    (toI prog s q)) 0 x,
   Vector.ofFn fun l : Fin 25 =>
    (((leanIsaInstance prog s).column (toI prog s q) (outCol l)).values.getD x 0).lane)

private theorem join_segments (a : KeccakState) :
    roundsFrom 12 12 (roundsFrom 0 12 a) = keccakF1600 a := by
  unfold roundsFrom keccakF1600
  rw [← List.foldl_append]
  rfl

private theorem input_at (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (x : Fin (2 ^ s.τ 5)) :
    (stackRow prog s q x).1 = inState (s.τ 5) (qkOf (verifierLayout prog s) q) 0 x :=
  state_eq_inState prog s q 0 (by decide) x

private theorem decode_lane (a : KeccakState) (l : Fin 25) : (laneWord a l).lane = a[l.val] :=
  lane_eq a l.isLt

private theorem output_at (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (x : Fin (2 ^ s.τ 5)) (l : Fin 25) :
    (stackRow prog s q x).2[l.val] =
      (roundsFrom 12 12 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x))[l.val] := by
  change (Vector.ofFn _)[l.val] = _
  rw [Vector.getElem_ofFn]
  let a := roundsFrom 12 12 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)
  have read : (((leanIsaInstance prog s).column (toI prog s q) (outCol l)).values.getD x 0).lane =
      (laneWord a l).lane := congrArg K.lane (outCol_getD prog s q l x.isLt)
  exact read.trans (decode_lane a l)

/-- When the first twelve rounds match the committed middle state, all twenty-five
derived lane columns give the full twenty-four-round output at every row. -/
theorem valid_rows (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (valid : RegionValid (s.τ 5) (qkOf (verifierLayout prog s) q)) (x : Fin (2 ^ s.τ 5)) :
    Trace.Valid (stackRow prog s q x) := by
  let col := qkOf (verifierLayout prog s) q
  have full : roundsFrom 12 12 (inState (s.τ 5) col 1 x) =
      keccakF1600 (inState (s.τ 5) col 0 x) :=
    (congrArg (roundsFrom 12 12) (valid x x.isLt)).trans (join_segments _)
  have output : (stackRow prog s q x).2 = roundsFrom 12 12 (inState (s.τ 5) col 1 x) :=
    Vector.ext (fun i hi => output_at prog s q x ⟨i,hi⟩)
  exact (output.trans full).trans (congrArg keccakF1600 (input_at prog s q x).symm)

/-- A witness consists of any byte string, any finite path through the same candidate
and an incorrect digest returned by upstream's padded Keccak replay on the path. -/
def wrongReplay (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog) : Prop :=
  ∃ (msg : List UInt8) (path : List (Fin (2 ^ s.τ 5))) (digest : Digest256),
    Trace.replay msg (path.map (stackRow prog s q)) = some digest ∧ digest ≠ keccak256 msg

theorem invalid_of_wrong_replay (prog : LeanIsaProgram) (s : Sizes)
    (q : Column (verifierLayout prog s).stackLog) (bad : wrongReplay prog s q) :
    ¬ RegionValid (s.τ 5) (qkOf (verifierLayout prog s) q) := by
  obtain ⟨msg,path,digest,replay,wrong⟩ := bad
  intro valid
  apply wrong
  apply (Trace.replay_sound replay).2
  intro r hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  exact valid_rows prog s q valid x

private theorem raw_mono {α : Type} (W : SignedVerifier.WireProver)
    (p : VerifierProgram α) (h : List Ev) (f g : α → List Ev → ℝ≥0∞)
    (le : ∀ a h', f a h' ≤ g a h') :
    SignedVerifier.rawExpect W f p h ≤ SignedVerifier.rawExpect W g p h := by
  induction p generalizing h with
  | ret a => exact le a h
  | fail => exact le_rfl
  | read k ih =>
    simp only [SignedVerifier.rawExpect]
    split <;> first | exact ih _ _ | exact le_rfl
  | sample k ih => exact avgE_mono fun r => ih r _
  | grind n k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [SignedVerifier.rawExpect]
    cases answer h i ps <;> first | exact le_rfl | exact ih _ _

/-- One bound for the existence of any incorrect padded replay on the actual input
and derived output columns of one fixed candidate stack. Paths, messages and the
values reported by the table prover are unrestricted. The opening condition refers
to the q_keccak column of that same candidate. -/
theorem any_wrong_digest (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (P : Nat) (height : s.τ 5 = P+4) (rest : List (Option E))
    (input : PublicInput)
    (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) (qkOf (verifierLayout prog s) q) z.2.2 ∧
        wrongReplay prog s q))
      (TablePoint.observedExecution (tablePhase rest) computedBytecodeValue
        (bytecodeWords prog) (publicInputDigest input)) hist ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  apply le_trans _ (ChainedExecution.equations P (qkOf (verifierLayout prog s) q) rest
    computedBytecodeValue (bytecodeWords prog) (publicInputDigest input) W hist)
  apply raw_mono
  intro z _
  apply indE_mono
  rintro ⟨hz,opened,bad⟩
  refine ⟨hz,opened,fun claims => ?_⟩
  exact invalid_of_wrong_replay prog s q bad (height.symm ▸ claims.2)

end AnnexC.DerivedDigest
