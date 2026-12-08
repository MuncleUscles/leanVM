import NativeGkrOpening

namespace AnnexC.GkrTransfer
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option maxRecDepth 8192

private def isRead : Ev → Bool
  | .read _ => true
  | _ => false

def scalarReads (h : List Ev) : Nat := h.countP isRead

private theorem after_read (h : List Ev) (x : E) :
    scalarReads (h++[.read x]) = scalarReads h+1 := by simp [scalarReads,List.countP_append,isRead]

private theorem after_sample (h : List Ev) (x : E) :
    scalarReads (h++[.sample x]) = scalarReads h := by simp [scalarReads,List.countP_append,isRead]

/-- Use the fixed proof's scalars at read instructions in the upstream interactive interpreter. -/
def tapeStrategy (S : Strategy) (tape : List E) (base : Nat) : Strategy :=
  {S with msg := fun h => (tape.drop (scalarReads h-base)).headD 0}

def tapePay {A : Type} (pay : A → List E → ℝ≥0∞) (tape : List E) (base : Nat) (a : A) (h : List Ev) :=
  if scalarReads h-base ≤ tape.length then pay a (tape.drop (scalarReads h-base)) else 0

private theorem exhausted {A : Type} (S : Strategy) (tape : List E) (base : Nat)
    (pay : A → List E → ℝ≥0∞) (p : VerifierProgram A) (only : Scalar p) (h : List Ev)
    (past : tape.length < scalarReads h-base) :
    expect (tapeStrategy S tape base) p h (tapePay pay tape base) = 0 := by
  induction p generalizing h with
  | ret a => exact ite_eq_right (Nat.not_le_of_lt past)
  | fail => rfl
  | read k ih =>
    apply ih _ (only _)
    rw [after_read]; omega
  | sample k ih =>
    apply le_antisymm _ zero_le
    apply avgE_le_of_le
    intro x
    exact (ih x (only _) _ (by rwa [after_sample])).le
  | grind | commit | query => exact only.elim

private theorem drop_next {A : Type} (xs : List A) (n : Nat) :
    xs.drop (n+1) = (xs.drop n).tail := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs with
    | nil => simp
    | cons x xs => simpa only [List.drop_succ_cons] using ih xs

private theorem tape_eq {A : Type} (S : Strategy) (tape : List E) (base : Nat)
    (pay : A → List E → ℝ≥0∞) (p : VerifierProgram A) (only : Scalar p) (h : List Ev)
    (begun : base ≤ scalarReads h) (room : scalarReads h-base ≤ tape.length) :
    ideal pay p (tape.drop (scalarReads h-base)) =
      expect (tapeStrategy S tape base) p h (tapePay pay tape base) := by
  induction p generalizing h with
  | ret a => exact (ite_eq_left room).symm
  | fail => rfl
  | sample k ih =>
    apply congrArg avgE
    funext x
    have e := ih x (only x) (h++[.sample x]) (by rwa [after_sample]) (by rwa [after_sample])
    rw [after_sample] at e
    exact e
  | read k ih =>
    let m := scalarReads h-base
    let S' := tapeStrategy S tape base
    have next (x : E) : scalarReads (h++[.read x])-base = m+1 := by rw [after_read]; dsimp [m]; omega
    cases tapeNow : tape.drop (scalarReads h-base) with
    | nil =>
      change 0 = expect S' (k (S'.msg h)) (h++[.read (S'.msg h)]) _
      apply Eq.symm
      apply exhausted S tape base pay _ (only _)
      rw [next]
      have len := congrArg List.length tapeNow
      simp only [List.length_drop,List.length_nil] at len
      dsimp [m]; omega
    | cons x xs =>
      have choose : S'.msg h = x := by
        change (tape.drop (scalarReads h-base)).headD 0 = x
        rw [tapeNow]; rfl
      change ideal pay (k x) xs = expect S' (k (S'.msg h)) (h++[.read (S'.msg h)]) _
      rw [choose]
      have len := congrArg List.length tapeNow
      simp only [List.length_drop,List.length_cons] at len
      have tail : tape.drop (scalarReads (h++[.read x])-base) = xs := by rw [next,drop_next]; simp [m,tapeNow]
      rw [←tail]
      exact ih x (only x) _ (by rw [after_read]; omega) (by rw [next]; dsimp [m]; omega)
  | grind | commit | query => exact only.elim

/-- Exact comparison with the native interactive strategy interpreter from any
initial history. A too-short proof stream has the native rejection's zero payoff. -/
theorem ideal_is_interactive {A : Type} (S : Strategy) (p : VerifierProgram A) (only : Scalar p)
    (tape : List E) (h : List Ev) (pay : A → List E → ℝ≥0∞) :
    ideal pay p tape = expect (tapeStrategy S tape (scalarReads h)) p h (tapePay pay tape (scalarReads h)) := by
  simpa only [Nat.sub_self,List.drop_zero] using tape_eq S tape (scalarReads h) pay p only h le_rfl (by omega)

/-- The pinned compiled bus GKR verifier, compared to the same program interpreted
by the interactive prover interface, including final GKR result and unread tape. -/
theorem deployed_interactive (prog : LeanIsaProgram) (sizes : Sizes) (ha : sizes.Admissible prog)
    (s : VerifierProgramState) (log : Edges) (gr : s.sponge.ground = none)
    (clean : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (pay : E × List E × List E → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1) (S : Strategy) (h : List Ev) :
    let l := verifierLayout prog sizes
    let G := verifyGkrGrandProducts (busLayout [0,l.logMemory,l.logBytecode] l.push).depth
    real pay G s log ≤ expect (tapeStrategy S s.stream (scalarReads h)) G h (tapePay pay s.stream (scalarReads h))
      + (2:ℝ≥0∞)⁻¹ ^ 436 := by
  dsimp only
  rw [←ideal_is_interactive S _ (scalar_gkr _) s.stream h pay]
  exact deployed_grand_products prog sizes ha s log gr clean length pay unit

end AnnexC.GkrTransfer
