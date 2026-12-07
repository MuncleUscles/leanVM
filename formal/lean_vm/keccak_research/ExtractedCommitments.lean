import NativeWhirGroupCertificate
import LeanVM.Protocol.Compile.Rom.History

/-! Extract every interactive commitment from the same two digest halves and
dimensions consumed by the pinned compiled verifier. -/
namespace AnnexC.ExtractedCommitments
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.Whir.Sound VerifierProgram AnnexC.RingOpening AnnexC.CommitmentSelection
open AnnexC.RootSoundness AnnexC.PackedEvaluation AnnexC.Interactive
open scoped ENNReal

/-- Scalar wires, the two root words, and the hash answers available at each
commitment may all depend on the complete interactive history. -/
structure Replies where
  scalar : List Ev → Wires
  halves : List Ev → E × E
  hashes : List Ev → Bytes → Option Digest256

noncomputable def prover (P : VerifierProgram Unit) (r : Replies) : SignedVerifier.WireProver where
  scalar := r.scalar
  word h := match P.after h with
    | some (.commit ht w _) => Rom.extract (r.hashes h) (digestFromHalves (r.halves h)) ht w
    | _ => fun _ => []

theorem at_commit {P : VerifierProgram Unit} (r : Replies) {h : List Ev} {ht w : Nat}
    {k : VerifierProgram Unit} (scheduled : P.after h = some (.commit ht w k)) :
    (prover P r).word h = Rom.extract (r.hashes h) (digestFromHalves (r.halves h)) ht w := by
  simp [prover,scheduled]

/-- On the compiled transcript, reading and absorbing the two root halves
records this same word, with the height and width at this instruction. -/
theorem compiled_commit {P : VerifierProgram Unit} (r : Replies) {h : List Ev} {ht w : Nat}
    {k : VerifierProgram Unit} (scheduled : P.after h = some (.commit ht w k))
    (F : KeccakState → Option KeccakState) (s : VerifierProgramState) (xs : List E)
    (stream : s.stream = (r.halves h).1 :: (r.halves h).2 :: xs) (ready : s.sponge.ground = none) :
    Rom.xrun (r.hashes h) F (.commit ht w k) s h =
      (absorb (m:=Option) F s.sponge (r.halves h).1 dsObserve).bind fun sp0 =>
        (absorb (m:=Option) F sp0 (r.halves h).2 dsObserve).bind fun sp1 =>
          Rom.xrun (r.hashes h) F k
            { s with sponge := sp1, stream := xs, roots := s.roots ++ [(digestFromHalves (r.halves h),ht,w)] }
            (h++[.commit ht w ((prover P r).word h)]) := by
  rw [Rom.xrun,stream,ready,at_commit r scheduled]

/-- On the collision-free hash answers used by an authenticated phase, every
returned row agrees with the commitment word in the interactive experiment.
This includes indices wrapped to the actual tree height and repeated queries. -/
theorem opened_rows {P : VerifierProgram Unit} (r : Replies) {h : List Ev} {ht w : Nat}
    {k : VerifierProgram Unit} (scheduled : P.after h = some (.commit ht w k))
    (distinct : Rom.AnswersInj (r.hashes h)) (ps : List Nat) (phase : List Opening)
    {rows : List (List K)} (checked : openPhaseWithHash (m:=Option) (r.hashes h)
      (digestFromHalves (r.halves h)) ht w ps phase = some (some rows)) :
    rows = ps.map fun i => (prover P r).word h (i % 2^ht) := by
  rw [at_commit r scheduled]
  exact Rom.rows_of_openPhase distinct _ _ _ _ _ checked

private noncomputable def closing (layout : Layout) (rate : Nat) (req : Request) : VerifierProgram Unit :=
  (verifyStackedOpeningG layout.stackLog rate (req.claims layout)).bind fun _ => .ret ()

private noncomputable def body (d : Digest256) (lr : Layout × Nat) : VerifierProgram Unit :=
  (commitStack lr.1.stackLog lr.2).bind fun _ => (front lr.1 d).bind (closing lr.1 lr.2)

private theorem decompose (code : List K) (d : Digest256) :
    verifyExecution computedBytecodeValue code d = (readAnnouncedSizes code).bind (body d) := by
  rw [← whole]
  apply congrArg ((readAnnouncedSizes code).bind)
  funext lr
  simp only [body,withRoot,front_split,VerifierProgram.bind_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
  have η : (fun _ : Unit => VerifierProgram.ret ()) = VerifierProgram.ret := by
    funext u; cases u; rfl
  simp only [η,VerifierProgram.bind_ret]
  congr 1
  funext u
  apply congrArg ((front lr.1 d).bind)
  funext req
  exact (verifyStackedOpeningG_unit _ _ _).symm

/-- At the root and every later WHIR commitment, the next instruction determines
the width used by leanVM's own Merkle extractor. -/
theorem valid (code : List K) (d : Digest256) (r : Replies) (l : List Ev) (lr : Layout × Nat)
    (announced : (readAnnouncedSizes code).after l = some (.ret lr)) :
    validWords lr.1 lr.2 d (prover (verifyExecution computedBytecodeValue code d) r).decoded l := by
  let P := verifyExecution computedBytecodeValue code d
  let W := prover P r
  have ha : P.after l = some (body d lr) := by
    rw [show P = _ from decompose code d]
    exact after_bind_of_after (body d) _ _ announced
  intro lv tail cfg
  let sh := levelShape lr.1.stackLog lv (2^lv.fold)
  have root : commitStack lr.1.stackLog lr.2 = .commit sh.1 sh.2 (.ret ()) := by
    simp [sh,commitStack,cfg,Verifier.liftOption,VerifierProgram.readCommitment,
      VerifierProgram.bind_eq,VerifierProgram.bind]
  have entry : P.after l = some (.commit sh.1 sh.2 ((front lr.1 d).bind (closing lr.1 lr.2))) := by
    rw [ha,body,root]
    rfl
  constructor
  · change WellShaped sh.2 (W.word l)
    rw [show W.word l = _ from at_commit r entry]
    exact Rom.wellShaped_extract _ _ _ _
  · let event := Ev.commit sh.1 sh.2 (W.word l)
    intro lf req _ completed lg ht w k _ inner
    have finish : P.after ((l++[event])++lf++lg) =
        some (.commit ht w (k.bind fun _ => .ret ())) := by
      have rootDone : P.after (l++[event]) = some ((front lr.1 d).bind (closing lr.1 lr.2)) := by
        rw [after_append_single event entry]
        simp [event,VerifierProgram.after]
      rw [List.append_assoc, VerifierProgram.after_append,rootDone]
      change ((front lr.1 d).bind _).after (lf++lg) = _
      rw [after_bind_append _ completed lg]
      exact after_bind_of_after _ _ _ inner
    change WellShaped w (W.word (((l++[event])++lf)++lg))
    rw [show W.word _ = _ from at_commit r finish]
    exact Rom.wellShaped_extract _ _ _ _

/-- All 60 admitted height/rate pairs, adaptive Merkle roots, complete returned
claim set and every padded replay. This is the interactive experiment with
fresh uniform challenges; the prover has no width hypothesis. -/
theorem signed_all (prog : LeanIsaProgram) (input : PublicInput) (r : Replies) :
    let code := bytecodeWords prog
    let d := publicInputDigest input
    SignedVerifier.rawExpect (prover (verifyExecution computedBytecodeValue code d) r)
      (fun z t => indE (¬AnnouncedSoundness.good prog z t)) (observed code d) [] ≤
        ((2 : ℝ≥0∞)⁻¹)^105 :=
  NativeWhirGroupCertificate.signed_all _ _ _ (fun l lr _ ret => valid _ _ _ l lr ret)

end AnnexC.ExtractedCommitments

