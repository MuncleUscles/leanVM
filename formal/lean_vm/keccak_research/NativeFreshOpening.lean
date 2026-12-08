import NativeFreshGroup

namespace AnnexC.FreshOod
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.CommitmentSelection
open scoped ENNReal

theorem uniform_samples (n : Nat) (S : Strategy) (h : List Ev) (f : List E → List Ev → ℝ≥0∞) :
    expect S (sampleChallenges n) h f =
      uniformPoint n (fun z => f z (h ++ z.map Ev.sample)) := by
  induction n generalizing h f with
  | zero => simp [uniformPoint,sampleChallenges,expect,evaluate]
  | succ n ih =>
    simp only [sampleChallenges,VerifierProgram.bind_eq,expect_bind]
    change avgE (fun c => expect S (sampleChallenges n) (h++[.sample c]) _) = avgE _
    apply congrArg avgE
    funext c
    rw [ih]
    apply congrArg (uniformPoint n)
    funext z
    simp [expect,evaluate,List.append_assoc]

/-- The suffix after the real OOD coordinates: read the adaptive response,
run the bus, then run all remaining verifier stages. -/
noncomputable def afterPoint (layout : Layout) (rate : Nat)
    (check : List K → List E → E → VerifierProgram Unit) (d : Digest256)
    (S : Strategy) (h : List Ev) (z : List E) (f : StackObservation → List Ev → ℝ≥0∞) : ℝ≥0∞ :=
  let hist := (h ++ [.grind Whir.oodGrindingBits]) ++ z.map Ev.sample
  expect S readScalar hist fun y t =>
    expect S (verifyBusBalance check layout) t fun bus t' =>
      expect S (stages layout rate (oodClaim z y) bus d) t' f

theorem native_ood_uniform (layout : Layout) (rate : Nat)
    (check : List K → List E → E → VerifierProgram Unit) (d : Digest256)
    (S : Strategy) (h : List Ev) (f : StackObservation → List Ev → ℝ≥0∞) :
    uniformPoint layout.stackLog (fun z => afterPoint layout rate check d S h z f) =
      expect S (afterCommit check layout rate d) h f := by
  simp only [afterCommit,Front.readOod_eq,VerifierProgram.bind_eq,expect_bind]
  change _ = expect S (sampleChallenges layout.stackLog) (h++[.grind Whir.oodGrindingBits]) _
  rw [uniform_samples]
  rfl

/-- All fresh OOD draws in the native permutation model, followed by the
interactive verifier suffix. For a finite candidate family count only
candidates consistent with the scalar actually read after the draw. -/
theorem native_fresh_opening (prog : LeanIsaProgram) (s : Sizes) (P rate n : Nat)
    (height : (verifierLayout prog s).stackLog = n+1)
    (check : List K → List E → E → VerifierProgram Unit) (input : Digest256)
    (cands : Set (Column (verifierLayout prog s).stackLog)) (finite : cands.Finite)
    (L : Nat) (card : cands.ncard ≤ L) (S : Strategy) (h : List Ev)
    (b : ℝ≥0∞) (bound : FixedBound prog s P rate input b)
    (log : Edges) (x : KeccakState) {H : Nat} (hlen : log.length+n ≤ H)
    (room : H < population KeccakState) :
    let layout := verifierLayout prog s
    let bad := fun (r : StackObservation) (_ : List Ev) => indE
      (∃ q ∈ cands, allHold q r.2 ∧ ¬ PublicStatement.holds (P+4) (qkOf layout q) r.1.1 r.1.2)
    freshGroup n log x (fun z => afterPoint layout rate check input S h z bad) ≤
      correction KeccakState H ^ (n+1) * ((2:ℝ≥0∞)⁻¹ ^ Whir.oodGrindingBits *
        ((1+oodError L layout.stackLog)*b)) := by
  dsimp only
  apply (fresh_group_bound n log x _ hlen room).trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [←height,native_ood_uniform]
  exact NativeOodOccupancy.after_commit prog s P rate check input cands finite L card
    (by omega) S h b bound

end AnnexC.FreshOod
