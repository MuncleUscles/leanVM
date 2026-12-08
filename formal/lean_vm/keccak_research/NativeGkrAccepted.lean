import NativeGkrSeededStages

namespace AnnexC.GkrTransfer.Pow.Accepted
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Concatenation executes the second native program on the precise state
and oracle log returned by the first, propagating rejection. -/
theorem run_seq {A B : Type} (p : VerifierProgram A) (f : A → VerifierProgram B) (s : VerifierProgramState) :
    Compile.run perm (p.bind f) s = (do
      match ← Compile.run perm p s with
      | none => pure none
      | some (a,t) => Compile.run perm (f a) t) := by
  induction p generalizing s with
  | ret a | fail => simp [VerifierProgram.bind,Compile.run]
  | read k ih =>
    simp only [VerifierProgram.bind,Compile.run]
    split <;> simp [bind_assoc,ih]
  | sample k ih =>
    simp only [VerifierProgram.bind,Compile.run,bind_assoc]
    congr 1
    funext z
    rcases z with ⟨c,sp⟩
    exact ih _ _
  | grind b k ih =>
    simp only [VerifierProgram.bind,Compile.run]
    split
    · simp only [bind_assoc]
      congr 1; funext z; rcases z with ⟨pow,sp⟩
      split <;> simp [ih]
    · simp
  | commit ht w k ih =>
    simp only [VerifierProgram.bind,Compile.run]
    split <;> simp [bind_assoc,ih]
  | query i ps k ih =>
    simp only [VerifierProgram.bind,Compile.run]
    split
    · simp only [bind_assoc]
      congr 1; funext z; cases z <;> simp [ih]
    · simp

abbrev Captured := (Layout × Nat) × StackClaim × List ColumnClaim × Observations

noncomputable def capture (code : List K) (input : Digest256) : VerifierProgram Captured := do
  let lr ← readAnnouncedSizes code
  commitStack lr.1.stackLog lr.2
  let z ← PostCommit.withClaims lr.1 input
  return (lr,z)

noncomputable def finish (q : Captured) : VerifierProgram Unit := do
  let (lr,ood,claims,obs) := q
  let tw ← ringSwitch obs.2.2.1 obs.2.2.2
  verifyStackedOpening lr.1.stackLog lr.2 (ringSwitchClaim lr.1 tw.1 tw.2 ::
    claims.filterMap (·.onStack lr.1) ++ [ood])

theorem native (code : List K) (input : Digest256) :
    (capture code input).bind finish = verifyExecution computedBytecodeValue code input := by
  rw [PostCommit.verifier_factorization]
  simp only [capture,finish,VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

theorem short (code : List K) (input : Digest256) :
    (capture code input).bind (fun q => .ret q.2.2.2) =
      ((readAnnouncedSizes code).bind fun lr => (commitStack lr.1.stackLog lr.2).bind fun _ =>
        PostCommit.throughKeccak lr.1 input) := by
  simp only [capture,VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind,PostCommit.projection]

private noncomputable def captureRun (code : List K) (input : Digest256) (proof : Proof) :
    M (Option (Captured × VerifierProgramState)) := do
  let seed ← spongeSeedWith perm code input
  Compile.run perm (capture code input) ⟨⟨seed,[],none⟩,proof.stream,proof.openings,[]⟩

private noncomputable def finalCheck (q : Captured) (s : VerifierProgramState) : M Bool := do
  match ← Compile.run perm (finish q) s with
  | none => pure false
  | some (_,t) => pure (t.stream.isEmpty && t.openings.isEmpty)

/-- Return the recorded Keccak statement only if the real ring switch and
authenticated stacked opening succeed and the verifier consumes the proof. -/
noncomputable def observed (code : List K) (input : Digest256) (proof : Proof) : M (Option Observations) := do
  match ← captureRun code input proof with
  | none => pure none
  | some (q,t) =>
    let ok ← finalCheck q t
    pure (if ok then some q.2.2.2 else none)

theorem exact_verdict (code : List K) (input : Digest256) (proof : Proof) :
    Option.isSome <$> observed code input proof = verifyWith perm code input proof := by
  simp only [observed,captureRun,verifyWith,runProof,leanVmVerifierProgram,← native,VerifierProgram.bind_eq,
    VerifierProgram.pure_eq,VerifierProgram.bind_assoc,run_seq,map_bind,bind_assoc]
  congr 1
  funext seed
  congr 1
  funext o
  rcases o with _|⟨q,t⟩
  · simp
  · simp only [finalCheck,map_bind,bind_assoc]
    congr 1
    funext r
    rcases r with _|⟨u,last⟩
    · simp
    · cases u
      simp only [Compile.run,pure_bind,map_pure]
      cases last.stream.isEmpty <;> cases last.openings.isEmpty <;> rfl

private theorem captured_prefix (code : List K) (input : Digest256) (proof : Proof) :
    Seeded.runToKeccak code input proof.stream proof.openings =
      (fun r : Option (Captured × VerifierProgramState) => r.map (fun p => (p.1.2.2.2,p.2))) <$>
        captureRun code input proof := by
  simp only [Seeded.runToKeccak,← short,run_seq,captureRun,map_bind]
  congr 1
  funext seed
  rw [map_eq_bind_pure_comp]
  congr 1
  funext o
  rcases o with _|⟨q,t⟩ <;> rfl

private noncomputable def observationPay (ev : Observations → Prop) (r : Option Observations × Edges) :=
  r.1.elim 0 (fun z => indE (ev z))

/-- Later verifier rejection and trailing proof words can only reduce the
probability of a specified event on the Keccak observations. -/
theorem acceptance_le (code : List K) (input : Digest256) (proof : Proof)
    (log : Edges) (event : Observations → Prop) :
    mean ((observed code input proof).run log) (observationPay event) ≤
      mean ((Seeded.runToKeccak code input proof.stream proof.openings).run log)
        (paid (fun z _ => indE (event z))) := by
  rw [captured_prefix,StateT.run_map,mean_map']
  simp only [observed,StateT.run_bind,mean_seq]
  apply mean_le
  rintro ⟨_|⟨q,t⟩,l⟩ _
  · simp [StateT.run_pure,mean_ret,observationPay,paid]
  · change mean ((do let ok ← finalCheck q t; pure (if ok then some q.2.2.2 else none) : M _).run l)
      (observationPay event) ≤ indE (event q.2.2.2)
    rw [StateT.run_bind,mean_seq]
    apply mean_cap
    rintro ⟨ok,log'⟩
    cases ok <;> simp [StateT.run_pure,mean_ret,observationPay]

/-- Joint probability that the complete native verifier accepts, both returned
openings hold for the fixed column, and the reported lanes agree with the
fixed wrong-digest output table. The tape is fixed before the first IV query. -/
theorem padded_digest (P : Nat) (admitted : P+4 ≤ 23) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (prog : LeanIsaProgram) (input : Digest256)
    (a b : Four) (lo hi : E) (rest : List E) (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape)
    (hl : LayoutBounds lr.1) (hh : lr.1.tableLogHeights[opKeccak]? = some (P+4))
    (low : lr.1.stackLog ≠ 0) (height : lr.1.stackLog ≤ Whir.maxLogStack) (S : Strategy) (h : List Ev) :
    mean ((observed (bytecodeWords prog) input ⟨a.words++b.words++lo::hi::rest,os⟩).run [])
      (fun p => p.1.elim 0 (fun z => indE (openings (P+4) col z.2 ∧ z.1.2 = reported (P+4) out z.1.1))) ≤
        (2:ℝ≥0∞)⁻¹ ^ 152 := by
  apply (acceptance_le _ _ _ _ _).trans
  exact Seeded.padded_digest P admitted col out path replay wrong prog input a b lo hi rest os lr
    shape sizes valid hl hh low height S h

end AnnexC.GkrTransfer.Pow.Accepted
