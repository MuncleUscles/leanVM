import NativeOodCommitment

namespace AnnexC.FreshOod
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- Erasing the interpreter state after running its actual sampling instructions
gives exactly the collected coordinates, even with an arbitrary return map. -/
theorem samples_interp (n : Nat) (s : VerifierProgramState) {A : Type} (f : List E → A) :
    (fun o => o.map Prod.fst) <$> Compile.run perm
      ((VerifierProgram.sampleChallenges n).bind (fun zs => .ret (f zs))) s =
      (fun zs => some (f zs)) <$> collect n s.sponge := by
  induction n generalizing s f with
  | zero => simp [VerifierProgram.sampleChallenges,Compile.run,collect]
  | succ n ih =>
    have head : ((VerifierProgram.sampleChallenges (n+1)).bind fun zs => .ret (f zs)) =
        .sample (fun c => (VerifierProgram.sampleChallenges n).bind (fun cs => .ret (f (c::cs)))) := by
      change VerifierProgram.sample (fun c => ((VerifierProgram.sampleChallenges n).bind (fun cs => .ret (c::cs))).bind (fun zs => .ret (f zs))) = _
      simp [VerifierProgram.bind_assoc,VerifierProgram.bind]
    rw [head]
    simp only [Compile.run,collect,map_bind]
    congr 1
    funext p
    obtain ⟨c,t⟩ := p
    simpa [Function.comp_def] using ih {s with sponge:=t} (fun cs => f (c::cs))

/-- The nonce and coordinate prefix of the actual readOod program. -/
def prefixProgram (m : Nat) : VerifierProgram (List E) :=
  (VerifierProgram.grindProofOfWork Whir.oodGrindingBits).bind fun _ =>
    VerifierProgram.sampleChallenges m

theorem prefix_in_readOod (m : Nat) : readOod m = (prefixProgram m).bind (fun z =>
    VerifierProgram.readScalar.bind (fun y => .ret (oodClaim z y))) := by
  rw [LeanVM.Protocol.EndToEnd.Front.readOod_eq,prefixProgram,VerifierProgram.bind_assoc]

/-- On a passing grind, the interpreter consumes the nonce and keeps exactly
the coordinates computed by collect. On a failing grind it rejects immediately. -/
theorem prefix_interp (s : VerifierProgramState) (nonce : E) (rest : List E)
    (stream : s.stream = nonce::rest) (ground : s.sponge.ground = none) (m : Nat) :
    (fun o => o.map Prod.fst) <$> Compile.run perm (prefixProgram m) s =
    (do
      let (pow,t) ← absorbNonce perm s.sponge nonce
      if powOk Whir.oodGrindingBits pow then some <$> collect m t else pure none) := by
  change _ <$> Compile.run perm (.grind Whir.oodGrindingBits (VerifierProgram.sampleChallenges m)) s = _
  simp only [Compile.run,stream,ground,map_bind]
  congr 1
  funext p
  obtain ⟨w,t⟩ := p
  split
  · have eq := samples_interp m {s with sponge:=t,stream:=rest} id
    simpa only [id_eq,VerifierProgram.bind_ret] using eq
  · simp

theorem interpreted_attempt (s : VerifierProgramState) (nonce : E) (rest : List E)
    (stream : s.stream = nonce::rest) (ground : s.sponge.ground = none) (n : Nat)
    (log : Edges) (pay : List E → ℝ≥0∞) :
    mean ((Compile.run perm (prefixProgram (n+1)) s).run log) (fun p =>
      p.1.elim 0 (fun r => pay r.1)) =
    mean ((attempt s.sponge nonce n).run log) (fun p =>
      Rom.ind (powOk Whir.oodGrindingBits p.1.1 = true) * pay p.1.2) := by
  let weight := fun p : Option (List E) × Edges => p.1.elim 0 pay
  have erased : mean (((fun o => o.map Prod.fst) <$> Compile.run perm (prefixProgram (n+1)) s).run log) weight =
      mean ((Compile.run perm (prefixProgram (n+1)) s).run log) (fun p => p.1.elim 0 (fun r => pay r.1)) := by
    simp only [StateT.run_map,mean,OracleComp.tsum_prEvent_map_mul]
    apply tsum_congr; intro p
    cases p.1 <;> rfl
  rw [←erased,prefix_interp s nonce rest stream ground]
  simp only [attempt,StateT.run_bind,mean,OracleComp.tsum_prEvent_bind_mul]
  apply tsum_congr; intro p
  congr 1
  obtain ⟨⟨w,t⟩,ℓ⟩ := p
  by_cases ok : powOk Whir.oodGrindingBits w = true
  · simp only [ok,ite_true,StateT.run_map,StateT.run_pure,
      OracleComp.tsum_prEvent_pure_mul,OracleComp.tsum_prEvent_map_mul,weight,Option.elim_some,
      Rom.ind_of (show True from trivial),one_mul]
  · simp only [ite_eq_right ok,StateT.run_pure,OracleComp.tsum_prEvent_pure_mul,weight,Option.elim_none,
      Rom.ind_of_not ok,zero_mul,mul_zero,tsum_zero]

open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Whir.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.RootSoundness

/-- Apply the concrete bound with the actual grind and sample instructions.
A failed grind contributes zero and consumes no further permutation draws. -/
theorem interpreted_commitment (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (S : Strategy) (h : List Ev) (shape : ShapeOK₀ (verifierLayout prog s).stackLog rate (commits h))
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S h)
    (vs : VerifierProgramState) (nonce : E) (rest : List E)
    (stream : vs.stream = nonce::rest) (ground : vs.sponge.ground = none) (log : Edges) (H : Nat) (room : H < population KeccakState) :
    let layout := verifierLayout prog s
    let μ := layout.stackLog
    let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0)
    let bad := fun (r : StackObservation) (_ : List Ev) => indE
      (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
    mean ((Compile.run perm (prefixProgram (n+1)) vs).run log) (fun p =>
      p.1.elim 0 (fun z => afterPoint layout rate computedBytecodeValue (publicInputDigest input) S h z.1 bad)) ≤
      entryException vs.sponge nonce n H log +
        (correction KeccakState H ^ (n+1) * (7648888 / (2:ℝ≥0∞)^143) +
        (n:ℝ≥0∞) * repeatCharge H) := by
  let layout := verifierLayout prog s
  let μ := layout.stackLog
  let C := Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits h) 0)
  let bad := fun (r : StackObservation) (_ : List Ev) => indE
    (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
  let pay := fun z => afterPoint layout rate computedBytecodeValue (publicInputDigest input) S h z bad
  dsimp only
  apply (interpreted_attempt vs nonce rest stream ground n log pay).le.trans
  exact committed_nonce prog s ha rate n adm height input S h shape words vs.sponge nonce log H room

end AnnexC.FreshOod
