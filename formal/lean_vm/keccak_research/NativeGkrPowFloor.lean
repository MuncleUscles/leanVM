import NativeGkrPowSound

namespace AnnexC.GkrTransfer.Pow
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive
open scoped ENNReal
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- A lower bound on the sum of grinding widths along every path that returns.
A rejecting path contributes zero probability at any bound. -/
def GrindFloor {A : Type} : VerifierProgram A → Nat → Prop
  | .ret _, n => n = 0
  | .fail, _ => True
  | .read k, n | .sample k, n => ∀ x, GrindFloor (k x) n
  | .grind b k, n => ∃ t, n ≤ b+t ∧ GrindFloor k t
  | .commit _ _ k, n => GrindFloor k n
  | .query _ _ k, n => ∀ rows, GrindFloor (k rows) n

theorem floor_zero {A : Type} (p : VerifierProgram A) : GrindFloor p 0 := by
  induction p with
  | ret | fail => trivial
  | read k ih | sample k ih | query _ _ k ih => exact ih
  | grind b k ih => exact ⟨0,Nat.zero_le _,ih⟩
  | commit _ _ k ih => exact ih

theorem floor_add {A B : Type} {p : VerifierProgram A} {k : A → VerifierProgram B} {a b : Nat}
    (hp : GrindFloor p a) (hk : ∀ x, GrindFloor (k x) b) : GrindFloor (p >>= k) (a+b) := by
  induction p generalizing a with
  | ret x =>
    change a=0 at hp
    change GrindFloor (k x) (a+b)
    rw [hp,Nat.zero_add]
    exact hk x
  | fail => trivial
  | read f ih | sample f ih | query _ _ f ih => exact fun x => ih x (hp x)
  | grind w q ih =>
    obtain ⟨t,le,rest⟩ := hp
    exact ⟨t+b,by omega,ih rest⟩
  | commit _ _ q ih => exact ih hp

private theorem prefix_zero {A B : Type} {p : VerifierProgram A} {k : A → VerifierProgram B} {b : Nat}
    (hk : ∀ x, GrindFloor (k x) b) : GrindFloor (p >>= k) b := by
  simpa only [Nat.zero_add] using floor_add (floor_zero p) hk

private theorem suffix_zero {A B : Type} {p : VerifierProgram A} {k : A → VerifierProgram B} {a : Nat}
    (hp : GrindFloor p a) : GrindFloor (p >>= k) a := by
  simpa only [Nat.add_zero] using floor_add (k:=k) hp (fun x => floor_zero (k x))

private theorem grind_three : GrindFloor (VerifierProgram.grindProofOfWork (grindingBits (productBits-1))) 3 := by
  have b : grindingBits (productBits-1) = 3 := by decide
  rw [b]
  exact ⟨0,by decide,rfl⟩

attribute [local irreducible] GrindFloor verifyKeccakLayer keccakLayers verifyKeccak

theorem layer_floor (logSteps step : Nat) (claim : KeccakClaim) :
    GrindFloor (verifyKeccakLayer logSteps step claim) 3 := by
  unfold verifyKeccakLayer
  apply prefix_zero (p:=VerifierProgram.readScalars productBits)
  intro product
  apply prefix_zero (p:=VerifierProgram.require _)
  intro _
  exact suffix_zero grind_three

theorem layers_floor (logSteps : Nat) : ∀ (steps : List Nat) (c : KeccakClaim),
    GrindFloor (keccakLayers logSteps steps c) (3*steps.length)
  | [], _ => by simpa only [List.length_nil,Nat.mul_zero] using floor_zero (keccakLayers logSteps [] _)
  | step::steps, c => by
    simp only [keccakLayers,List.length_cons,Nat.mul_succ]
    rw [Nat.add_comm]
    exact floor_add (layer_floor logSteps step c) (fun q => layers_floor logSteps steps q)

theorem keccak_floor (logSteps : Nat) (inst output : List E) : GrindFloor (verifyKeccak logSteps inst output) 36 := by
  unfold verifyKeccak
  apply prefix_zero (p:=VerifierProgram.grindProofOfWork _)
  intro _
  apply prefix_zero (p:=VerifierProgram.sampleChallenges keccakSegmentBits)
  intro seg
  apply prefix_zero (p:=VerifierProgram.sampleChallenges keccakLaneBits)
  intro lanes
  apply prefix_zero (p:=if 1 < keccakSegments then VerifierProgram.readScalar else pure 0)
  intro c
  apply suffix_zero (p:=keccakLayers logSteps (List.range keccakDepth) (keccakFirstClaim inst seg lanes output c))
  have h := layers_floor logSteps (List.range keccakDepth) (keccakFirstClaim inst seg lanes output c)
  simpa only [List.length_range,show 3*keccakDepth=36 by decide] using h

end AnnexC.GkrTransfer.Pow
