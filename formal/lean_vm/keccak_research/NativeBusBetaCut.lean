import NativeBusVectorInterp
namespace AnnexC.BusBeta
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.BusVector AnnexC.BusFloor AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

theorem samples_snoc {A : Type} (n : Nat) (k : List E → E → VerifierProgram A) :
    ((VerifierProgram.sampleChallenges n).bind fun ws => VerifierProgram.sampleChallenge.bind (k ws)) =
    (VerifierProgram.sampleChallenges (n+1)).bind (fun cs => k (cs.take n) (cs.getD n 0)) := by
  induction n generalizing k with
  | zero =>
    rw [sample_cons]
    rfl
  | succ n ih =>
    rw [sample_cons, sample_cons (n+1)]
    apply congrArg VerifierProgram.sample
    funext c
    simpa only [List.take_succ_cons,List.getD_cons_succ] using ih (fun cs b => k (c::cs) b)

/-- The suffix after the bus mixing scalar starts at the GKR grand-product proof. -/
def afterBeta (layout : Layout) (weights : List E) (beta : E) : VerifierProgram BusResult := do
  let g ← verifyGkrGrandProducts (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth
  VerifierProgram.require (g.1 ≠ 0)
  let memory ← VerifierProgram.readScalars 2
  let memoryFinal ← VerifierProgram.readScalar
  let bytecodeFinal ← VerifierProgram.readScalar
  let (share, bytecodePoint, value) ← bytecodeShare weights (g.2.1.take layout.logBytecode)
  computedBytecodeValue layout.bytecode bytecodePoint value
  return busOut layout weights beta g.2.1 g.2.2 memory memoryFinal bytecodeFinal share bytecodePoint

theorem beta_grid (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog) :
    let l := verifierLayout prog s
    verifyBusBalance computedBytecodeValue l = (grid (bits l) 17).bind
      (fun cs => afterBeta l (cs.take 16) (cs.getD 16 0)) := by
  dsimp only
  rw [bus_grid prog s ha]
  simp only [grid,VerifierProgram.bind_assoc]
  apply congrArg (VerifierProgram.bind _)
  funext _
  exact samples_snoc 16 (afterBeta _)
end AnnexC.BusBeta
