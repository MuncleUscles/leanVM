import NativeIvTightRoot
import LeanVM.Protocol.Verifier.Cost

namespace AnnexC.GkrTransfer
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvDistribution
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Every move in the native program is a scalar read, a sample, a return or a rejection. -/
def Scalar {A : Type} : VerifierProgram A → Prop
  | .ret _ | .fail => True
  | .read k | .sample k => ∀ x, Scalar (k x)
  | .grind .. | .commit .. | .query .. => False

theorem scalar_bind {A B : Type} {p : VerifierProgram A} {k : A → VerifierProgram B}
    (hp : Scalar p) (hk : ∀ a, Scalar (k a)) : Scalar (p >>= k) := by
  induction p with
  | ret a => exact hk a
  | fail => trivial
  | read f ih | sample f ih => exact fun x => ih x (hp x)
  | grind | commit | query => exact hp.elim

private theorem scalar_reads : ∀ n, Scalar (VerifierProgram.readScalars n)
  | 0 => trivial
  | n+1 => scalar_bind (p:=VerifierProgram.readScalar) (fun _ => trivial)
      fun _ => scalar_bind (scalar_reads n) (fun _ => trivial)

private theorem scalar_samples : ∀ n, Scalar (VerifierProgram.sampleChallenges n)
  | 0 => trivial
  | n+1 => scalar_bind (p:=VerifierProgram.sampleChallenge) (fun _ => trivial)
      fun _ => scalar_bind (scalar_samples n) (fun _ => trivial)

private theorem scalar_grind {n : Nat} (h : n ≤ 8) :
    Scalar (VerifierProgram.grindProofOfWork (grindingBits n)) := by
  have zero : ∀ i < 9, grindingBits i = 0 := by decide
  rw [zero n (by omega)]
  trivial

private theorem scalar_require (q : Prop) [Decidable q] : Scalar (VerifierProgram.require q) := by
  unfold VerifierProgram.require
  split <;> trivial

private theorem scalar_round {count : Nat} (small : count ≤ 8) (v : E) (e : Option E) :
    Scalar (sumcheckRoundPoly count v e) := by
  cases e with
  | none => exact scalar_bind (p:=VerifierProgram.readScalar) (fun _ => trivial) fun _ =>
      scalar_bind (scalar_reads _) fun _ => scalar_bind (scalar_grind (by omega)) fun _ => trivial
  | some _ => exact scalar_bind (scalar_reads _) fun _ =>
      scalar_bind (scalar_grind (by omega)) fun _ => trivial

private theorem scalar_sumcheck {count : Nat} (small : count ≤ 8) :
    ∀ (v : E) (es : List (Option E)), Scalar (sumcheck v count es)
  | _, [] => trivial
  | v, e::es => scalar_bind (scalar_round small v e) fun _ =>
      scalar_bind (p:=VerifierProgram.sampleChallenge) (fun _ => trivial) fun _ =>
      scalar_bind (scalar_sumcheck small _ es) fun _ => trivial

private theorem scalar_step {step : Nat} (one : 1 ≤ step) (two : step ≤ 2)
    (last : Bool) (s : GkrState) : Scalar (gkrStep step last s) := by
  have pow : 2^step+1 ≤ 8 := by interval_cases step <;> decide
  have bits : (if last then 2*step else step) ≤ 8 := by split <;> omega
  exact scalar_bind (scalar_grind (n:=nTrees-1) (by decide)) fun _ =>
    scalar_bind (p:=VerifierProgram.sampleChallenge) (fun _ => trivial) fun _ =>
    scalar_bind (scalar_sumcheck pow _ _) fun _ =>
    scalar_bind (scalar_reads _) fun _ => scalar_bind (scalar_reads _) fun _ =>
    scalar_bind (scalar_reads _) fun _ => scalar_bind (scalar_require _) fun _ =>
    scalar_bind (scalar_grind bits) fun _ => scalar_bind (scalar_samples _) fun _ => trivial

private theorem scalar_layers : ∀ (n : Nat) (s : GkrState), Scalar (gkrLayers n s)
  | 0, _ => trivial
  | 1, s => scalar_bind (scalar_step le_rfl (by decide) true s) fun t => scalar_layers 0 t
  | n+2, s => by
    rw [gkrLayers]
    split
    · exact scalar_bind (scalar_step le_rfl (by decide) false s) fun t => scalar_layers (n+1) t
    · exact scalar_bind (scalar_step (by decide) le_rfl _ s) fun t => scalar_layers n t

/-- Pinned Statement/Verifier/Bus.lean:118–141. This bound on the instruction set
holds for all depths, including every early rejection by a child-product check. -/
theorem scalar_gkr (depth : Nat) : Scalar (verifyGkrGrandProducts depth) :=
  scalar_bind (p:=VerifierProgram.readScalar) (fun _ => trivial) fun _ =>
  scalar_bind (p:=VerifierProgram.readScalar) (fun _ => trivial) fun _ =>
  scalar_bind (scalar_layers depth _) fun _ => trivial

/-- Reference expectation for scalar programs. The same proof stream is consumed
in order and the actual program supplies all branches and arithmetic. -/
noncomputable def ideal {A : Type} (pay : A → List E → ℝ≥0∞) :
    VerifierProgram A → List E → ℝ≥0∞
  | .ret a, xs => pay a xs
  | .read k, x::xs => ideal pay (k x) xs
  | .sample k, xs => avgE fun c => ideal pay (k c) xs
  | _, _ => 0

theorem ideal_cap {A : Type} (pay : A → List E → ℝ≥0∞) (cap : ∀ a xs, pay a xs ≤ 1) :
    ∀ (p : VerifierProgram A) (xs : List E), ideal pay p xs ≤ 1
  | .ret a, xs => cap a xs
  | .read _, [] => zero_le_one
  | .read k, x::xs => ideal_cap pay cap (k x) xs
  | .sample k, xs => avgE_le_of_le fun c => ideal_cap pay cap (k c) xs
  | .fail, _ | .grind .., _ | .commit .., _ | .query .., _ => zero_le_one

noncomputable def paid {A : Type} (pay : A → List E → ℝ≥0∞)
    (r : Option (A × VerifierProgramState) × Edges) : ℝ≥0∞ :=
  r.1.elim 0 fun z => pay z.1 z.2.stream

theorem paid_cap {A : Type} (pay : A → List E → ℝ≥0∞) (cap : ∀ a xs, pay a xs ≤ 1)
    (r : Option (A × VerifierProgramState) × Edges) : paid pay r ≤ 1 := by
  rcases r with ⟨_|⟨a,s⟩,log⟩
  · exact zero_le_one
  · exact cap a s.stream

theorem fresh_duplex (sp : Sponge) (log : Edges) (clean : ¬sharedCap log sp.state) :
    Common.forwardLookup log (duplexInput sp) = none := by
  by_contra hit
  have mem := (hit_iff log (duplexInput sp)).mp hit
  exact clean ⟨duplexInput sp, by simpa [inputs] using mem, Rom.capOf_duplexInput sp⟩

/-- A fresh permutation call can charge a repeated capacity once. The without-
replacement correction costs at most δ on a continuation bounded by one. -/
theorem step_bound (log : Edges) (x : KeccakState) {H : Nat} (δ K : ℝ≥0∞)
    (fresh : Common.forwardLookup log x = none) (size : log.length ≤ H)
    (room : H < population KeccakState) (small : correction KeccakState H ≤ 1+δ)
    (F : KeccakState → ℝ≥0∞) (g : E → ℝ≥0∞) (cap : ∀ u, F u ≤ 1) (unit : ∀ c, g c ≤ 1)
    (point : ∀ u, ¬sharedCap ((x,u)::log) u → F u ≤ g (challengeOf u)+K) :
    ∑ u, forwardMass log x u * F u ≤ avgE g + K + (δ + repeatCharge H) := by
  let m := forwardMass log x
  let hit := fun u => Rom.ind (sharedCap ((x,u)::log) u)
  have pt (u) : F u ≤ (g (challengeOf u)+K) + hit u := by
    by_cases h : sharedCap ((x,u)::log) u
    · rw [show hit u = 1 from Rom.ind_of h]; exact (cap u).trans le_add_self
    · rw [show hit u = 0 from Rom.ind_of_not h,add_zero]; exact point u h
  have base := fresh_challenge log x fresh size room g
  have good : correction KeccakState H * avgE g ≤ avgE g + δ := by
    calc
      _ ≤ (1+δ)*avgE g := by gcongr
      _ = avgE g + δ*avgE g := by rw [add_mul,one_mul]
      _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left (avgE_le_of_le unit) zero_le).trans_eq (mul_one δ))
  calc
    _ ≤ ∑ u, m u * ((g (challengeOf u)+K)+hit u) :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (pt u) zero_le
    _ = (∑ u, m u*g (challengeOf u)) + K + ∑ u, m u*hit u := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,m,normalized,one_mul]
    _ ≤ (avgE g+δ) + K + repeatCharge H :=
      add_le_add (add_le_add (base.trans good) (le_refl K)) (fresh_cap log x fresh size room)
    _ = _ := by ac_rfl

end AnnexC.GkrTransfer
