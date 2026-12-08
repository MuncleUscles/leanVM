import NativeGkrRootVerifier

namespace AnnexC.GkrTransfer.Pow.RootReplay
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.BusFloor
open AnnexC.GkrTransfer.Pow.RootQueries
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private abbrev Ext (a b : Edges) := ∀ x y, Common.forwardLookup a x = some y → Common.forwardLookup b x = some y

private theorem cached (log : Edges) (x u : KeccakState) (seen : Common.forwardLookup log x = some u) :
    (perm x).run log = pure (u,log) := by simp [perm,Common.lazyRandomPermutation,StateT.run,StateT.mk,seen]

private theorem remembers {W : Type} [DecidableEq W] [Fintype W] [SampleableType W]
    (log : Common.PermutationEdges W) (x : W) (p : W × Common.PermutationEdges W)
    (seen : p ∈ support ((Common.lazyRandomPermutation (.forward x)).run log)) :
    (∀ a b, Common.forwardLookup log a = some b → Common.forwardLookup p.2 a = some b) ∧
      Common.forwardLookup p.2 x = some p.1 := by
  change p ∈ support (match Common.forwardLookup log x with
    | some u => pure (u,log)
    | none => (fun u => (u,(x,u)::log)) <$> Common.uniformAvoiding (log.map Prod.snd)) at seen
  cases h : Common.forwardLookup log x with
  | some u =>
    rw [h] at seen
    obtain rfl := OracleComp.eq_of_mem_support_pure _ seen
    exact ⟨fun _ _ h => h,h⟩
  | none =>
    rw [h] at seen
    obtain ⟨u,_,rfl⟩ := OracleComp.mem_support_map_peel
      (fun u => (u,(x,u)::log)) (Common.uniformAvoiding (log.map Prod.snd)) seen
    refine ⟨?_,by simp [Common.forwardLookup]⟩
    intro a b ha
    have ne : x ≠ a := by rintro rfl; rw [h] at ha; contradiction
    simpa [Common.forwardLookup,ne] using ha

/-- Re-executing a forward-oracle calculation from its terminal log consumes
no new permutation edges. All answers, and hence the result, are identical. -/
theorem replay {α : Type} (A : OracleComp Forward α) (init : Edges) (p : α × Edges)
    (seen : p ∈ support ((simulateQ (spec:=Forward) perm A).run init)) :
    Ext init p.2 ∧ ∀ final, Ext p.2 final → (simulateQ (spec:=Forward) perm A).run final = pure (p.1,final) := by
  induction A using OracleComp.inductionOn generalizing init with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure] at seen
    obtain rfl := OracleComp.eq_of_mem_support_pure _ seen
    exact ⟨fun _ _ h => h,fun _ _ => by simp⟩
  | query_bind x k ih =>
    have qsim : simulateQ (spec:=Forward) perm (liftM (OracleSpec.query (spec:=Forward) x) : OracleComp Forward KeccakState) = perm x := by simp [OracleSpec.query]
    simp only [simulateQ_bind,qsim,StateT.run_bind,mem_support_bind_iff] at seen
    obtain ⟨z,hz,hp⟩ := seen
    obtain ⟨preserve,atX⟩ := remembers init x z hz
    obtain ⟨later,back⟩ := ih z.1 z.2 hp
    refine ⟨fun a b h => later a b (preserve a b h),?_⟩
    intro final ext
    simp only [simulateQ_bind,qsim,StateT.run_bind,cached final x z.1 (ext _ _ (later _ _ atX)),pure_bind]
    exact back final ext

private def rawHeader (prog : LeanIsaProgram) (d : Digest256) (a b : Four) : OracleComp Forward KeccakState := do
  let iv ← fiatShamirIvWith RootVerifier.forwardCall (bytecodeWords prog)
  let seed ← RootVerifier.forwardCall (seedInput iv d)
  let u ← RootVerifier.forwardCall (headerInput seed a)
  RootVerifier.forwardCall (headerInput u b)

private theorem header_eq (prog : LeanIsaProgram) (d : Digest256) (a b : Four) :
    simulateQ (spec:=Forward) perm (rawHeader prog d a b) = WordHistory.drawHeader prog d a b := by
  have one (x : KeccakState) : simulateQ (spec:=Forward) perm (RootVerifier.forwardCall x) = perm x := by
    simp [RootVerifier.forwardCall]
  simp only [rawHeader,WordHistory.drawHeader,seededHeader,headerDraws,simulateQ_bind,one,fiatShamirIvWith,
    Common.simulateQ_keccak256With]

theorem header_cached (prog : LeanIsaProgram) (d : Digest256) (a b : Four) (p : KeccakState × Edges)
    (seen : p ∈ support ((WordHistory.drawHeader prog d a b).run [])) :
    (WordHistory.drawHeader prog d a b).run p.2 = pure p := by
  rw [← header_eq] at seen ⊢
  exact (replay _ _ p seen).2 _ fun _ _ h => h

private def finish (r : Option (List Verifier.StackClaim × VerifierProgramState)) : Bool :=
  match r with
  | none => false
  | some (_,s) => s.stream.isEmpty && s.openings.isEmpty

/-- The suffix actually checked after the eight size scalars and commitment
has the same ending log as full byte verification from the observed cache. -/
theorem suffix_log (prog : LeanIsaProgram) (input : PublicInput) (a b : Four) (lo hi : E)
    (tail : List E) (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words++b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape) (p : KeccakState × Edges)
    (seen : p ∈ support ((WordHistory.drawHeader prog (publicInputDigest input) a b).run [])) :
    (leanVmVerifier perm prog input ⟨a.words++b.words++lo::hi::tail,os⟩).run p.2 =
      (fun z => (finish z.1,z.2)) <$> (Compile.run perm (SignedWhir.afterRoot lr (publicInputDigest input))
        ⟨rootSponge p.1 lo hi,tail,os,[(digestFromHalves (lo,hi),shape)]⟩).run p.2 := by
  rw [leanVmVerifier,WhirClaims.native_at_header prog _ a b lo hi tail os lr shape sizes valid,
      StateT.run_bind,header_cached prog _ a b p seen,pure_bind,StateT.run_bind,SignedWhir.same_claims]
  rw [←bind_pure_comp]
  congr 1
  funext z
  rcases z with ⟨_|⟨cs,s⟩,l⟩ <;> rfl

theorem suffix_word (prog : LeanIsaProgram) (input : PublicInput) (a b : Four) (lo hi : E)
    (tail : List E) (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words++b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape) (p : KeccakState × Edges)
    (seen : p ∈ support ((WordHistory.drawHeader prog (publicInputDigest input) a b).run [])) :
    mean ((Compile.run perm (SignedWhir.afterRoot lr (publicInputDigest input))
      ⟨rootSponge p.1 lo hi,tail,os,[(digestFromHalves (lo,hi),shape)]⟩).run p.2) (fun z =>
        Rom.ind (RootWord.extracted p.2 (lo,hi) shape ≠ RootWord.extracted z.2 (lo,hi) shape)) ≤ (2:ℝ≥0∞)⁻¹^180 := by
  have bound := RootVerifier.verifier_word prog input ⟨a.words++b.words++lo::hi::tail,os⟩ p.2
    (digestFromHalves (lo,hi)) shape.1 shape.2 (RootVerifier.header_length prog _ a b p seen)
  rw [suffix_log prog input a b lo hi tail os lr shape sizes valid p seen,mean,OracleComp.tsum_prEvent_map_mul] at bound
  exact bound

end AnnexC.GkrTransfer.Pow.RootReplay
