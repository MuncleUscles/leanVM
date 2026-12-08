import NativeBusBetaThrough
namespace AnnexC.BusAdaptiveHeader
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

def rootStage (code : List K) : VerifierProgram (Layout × Nat) := (readAnnouncedSizes code).bind fun lr =>
  (commitStack lr.1.stackLog lr.2).bind (fun _ => .ret lr)

noncomputable def seededStage (code : List K) (iv d : Digest256) (a b : Four) (lo hi : E)
    (rest : List E) (os : List (List Opening)) := do
  let seed ← perm (seedInput iv d)
  Compile.run perm (rootStage code) ⟨⟨seed,[],none⟩,a.words++b.words++lo::hi::rest,os,[]⟩

def frame (lr : Layout × Nat) (shape : Nat × Nat) (lo hi : E) (rest : List E)
    (os : List (List Opening)) (v : KeccakState) : Option ((Layout × Nat) × VerifierProgramState) :=
  some (lr, ⟨rootSponge v lo hi,rest,os,[(digestFromHalves (lo,hi),shape)]⟩)

theorem exact_stage (code : List K) (iv d : Digest256) (a b : Four) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf code (a.words ++ b.words) = some lr) (valid : commitShapeOf lr.1.stackLog lr.2 = some shape)
    (lo hi : E) (rest : List E) (os : List (List Opening)) :
    seededStage code iv d a b lo hi rest os = (frame lr shape lo hi rest os) <$> seededHeader iv d a b := by
  unfold seededStage seededHeader
  rw [map_bind]
  apply congrArg (fun f => perm (seedInput iv d) >>= f)
  funext seed
  unfold rootStage
  rw [run_header perm code a b lr shape sizes valid seed lo hi rest os (fun l => .ret l)]
  unfold headerDraws
  rw [map_bind]
  simp only [Compile.run,bind_pure_comp]
  rfl
end AnnexC.BusAdaptiveHeader
