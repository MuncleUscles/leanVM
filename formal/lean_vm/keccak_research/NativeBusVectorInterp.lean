import NativeBusVectorKernel

namespace AnnexC.BusVector
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection
open AnnexC.BusWalk AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

def grid (width m : Nat) : VerifierProgram (List E) :=
  (VerifierProgram.grindProofOfWork width).bind fun _ => VerifierProgram.sampleChallenges m

def afterWeights (layout : Layout) (weights : List E) : VerifierProgram BusResult := do
  let beta ← VerifierProgram.sampleChallenge
  let g ← verifyGkrGrandProducts
    (busLayout [0, layout.logMemory, layout.logBytecode] layout.push).depth
  VerifierProgram.require (g.1 ≠ 0)
  let memory ← VerifierProgram.readScalars 2
  let memoryFinal ← VerifierProgram.readScalar
  let bytecodeFinal ← VerifierProgram.readScalar
  let (share, bytecodePoint, value) ← bytecodeShare weights (g.2.1.take layout.logBytecode)
  computedBytecodeValue layout.bytecode bytecodePoint value
  return busOut layout weights beta g.2.1 g.2.2 memory memoryFinal bytecodeFinal share
    bytecodePoint

theorem bus_grid (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog) :
    let l := verifierLayout prog s
    verifyBusBalance computedBytecodeValue l = (grid (bits l) 16).bind (afterWeights l) := by
  let l := verifierLayout prog s
  have depth : (busLayout [0,l.logMemory,l.logBytecode] l.push).depth < 64 := by
    rw [busLayout_depth_verifier]
    exact lt_of_le_of_lt (busDepth_le ha) (by decide)
  dsimp only [l] at depth
  dsimp only
  rw [verifyBusBalance_eq]
  simp only [VerifierProgram.require,ite_eq_left depth,VerifierProgram.bind_eq,VerifierProgram.ret_bind,
    grid,VerifierProgram.bind_assoc]
  rfl

noncomputable def afterVector (l : Layout) (rate : Nat) (d : Digest256) (S : Strategy)
    (h : List Ev) (z : List E) (f : StackObservation → List Ev → ℝ≥0∞) (ws : List E) :=
  let t := atAnswer h z
  let y := S.msg t
  expect S (afterWeights l ws) ((((t ++ [.read y]) ++ [.grind (bits l)]) ++ ws.map Ev.sample)) fun bus t' =>
    expect S (stages l rate (oodClaim z y) bus d) t' f

theorem uniform_bus (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate : Nat) (d : Digest256) (S : Strategy) (h : List Ev) (z : List E)
    (f : StackObservation → List Ev → ℝ≥0∞) :
    let l := verifierLayout prog s
    uniformPoint 16 (afterVector l rate d S h z f) = afterPoint l rate computedBytecodeValue d S h z f := by
  dsimp only
  unfold afterPoint
  rw [bus_grid prog s ha]
  have pos : bits (verifierLayout prog s) ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) (bus_grind prog s))
  simp only [grid, expect_bind, VerifierProgram.grindProofOfWork, pos, ite_false]
  change _ = expect S (VerifierProgram.sampleChallenges 16) _ _
  rw [uniform_samples]
  rfl

theorem width_interp (width : Nat) (pos : width ≠ 0) (s : VerifierProgramState) (nonce : E) (rest : List E)
    (stream : s.stream = nonce::rest) (ground : s.sponge.ground = none) (m : Nat) :
    (fun o => o.map Prod.fst) <$> Compile.run perm (grid width m) s =
    (do
      let (pow,t) ← absorbNonce perm s.sponge nonce
      if powOk width pow then some <$> collect m t else pure none) := by
  simp only [grid,VerifierProgram.grindProofOfWork,pos,ite_false,VerifierProgram.bind]
  simp only [Compile.run,stream,ground,map_bind]
  congr 1
  funext p
  obtain ⟨w,t⟩ := p
  split
  · have eq := samples_interp m {s with sponge:=t,stream:=rest} id
    simpa only [id_eq,VerifierProgram.bind_ret] using eq
  · simp

theorem width_attempt (width : Nat) (pos : width ≠ 0) (s : VerifierProgramState) (nonce : E) (rest : List E)
    (stream : s.stream = nonce::rest) (ground : s.sponge.ground = none) (n : Nat)
    (log : Edges) (pay : List E → ℝ≥0∞) :
    mean ((Compile.run perm (grid width (n+1)) s).run log) (fun p =>
      p.1.elim 0 (fun r => pay r.1)) =
    mean ((attempt s.sponge nonce n).run log) (fun p =>
      Rom.ind (powOk width p.1.1 = true) * pay p.1.2) := by
  let weight := fun p : Option (List E) × Edges => p.1.elim 0 pay
  have erased : mean (((fun o => o.map Prod.fst) <$> Compile.run perm (grid width (n+1)) s).run log) weight =
      mean ((Compile.run perm (grid width (n+1)) s).run log) (fun p => p.1.elim 0 (fun r => pay r.1)) := by
    simp only [StateT.run_map,mean,OracleComp.tsum_prEvent_map_mul]
    apply tsum_congr; intro p
    cases p.1 <;> rfl
  rw [←erased,width_interp width pos s nonce rest stream ground]
  simp only [attempt,StateT.run_bind,mean,OracleComp.tsum_prEvent_bind_mul]
  apply tsum_congr; intro p
  congr 1
  obtain ⟨⟨w,t⟩,ℓ⟩ := p
  by_cases ok : powOk width w = true
  · simp only [ok,ite_true,StateT.run_map,StateT.run_pure,
      OracleComp.tsum_prEvent_pure_mul,OracleComp.tsum_prEvent_map_mul,weight,Option.elim_some,
      Rom.ind_of (show True from trivial),one_mul]
  · simp only [ite_eq_right ok,StateT.run_pure,OracleComp.tsum_prEvent_pure_mul,weight,Option.elim_none,
      Rom.ind_of_not ok,zero_mul,mul_zero,tsum_zero]

end AnnexC.BusVector
