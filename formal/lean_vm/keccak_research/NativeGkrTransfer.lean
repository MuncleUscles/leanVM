import NativeGkrScalar

namespace AnnexC.GkrTransfer
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

noncomputable def real {A : Type} (pay : A → List E → ℝ≥0∞) (p : VerifierProgram A)
    (s : VerifierProgramState) (log : Edges) := mean ((Compile.run perm p s).run log) (paid pay)

private theorem run_cap {A : Type} (pay : A → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1)
    (p : VerifierProgram A) (s : VerifierProgramState) (log : Edges) : real pay p s log ≤ 1 :=
  mean_cap _ _ 1 (paid_cap pay unit)

private def sampled (s : VerifierProgramState) (u : KeccakState) : VerifierProgramState :=
  {s with sponge:=⟨u,[],none⟩}

private def flushed (s : VerifierProgramState) (u : KeccakState) (x : E) (xs : List E) : VerifierProgramState :=
  {s with sponge:=⟨u,[(x,dsObserve)],none⟩,stream:=xs}

private def buffered (s : VerifierProgramState) (x : E) (xs : List E) : VerifierProgramState :=
  {s with sponge:={s.sponge with pending:=s.sponge.pending++[(x,dsObserve)]},stream:=xs}

private theorem sampled_run {A : Type} (k : E → VerifierProgram A) (s : VerifierProgramState)
    (gr : s.sponge.ground = none) :
    Compile.run perm (.sample k) s = (do
      let u ← perm (duplexInput s.sponge)
      Compile.run perm (k (challengeOf u)) (sampled s u)) := by
  simp [Compile.run,squeeze,gr,duplex,sampled]

private theorem flushed_run {A : Type} (k : E → VerifierProgram A) (s : VerifierProgramState)
    (x : E) (xs : List E) (stream : s.stream = x::xs) (gr : s.sponge.ground = none)
    (full : s.sponge.pending.length = rateScalars) :
    Compile.run perm (.read k) s = (do
      let u ← perm (duplexInput s.sponge)
      Compile.run perm (k x) (flushed s u x xs)) := by
  simp [Compile.run,stream,gr,Compile.absorb,full,duplex,flushed]

private theorem buffered_run {A : Type} (k : E → VerifierProgram A) (s : VerifierProgramState)
    (x : E) (xs : List E) (stream : s.stream = x::xs) (gr : s.sponge.ground = none)
    (space : s.sponge.pending.length ≠ rateScalars) :
    Compile.run perm (.read k) s = Compile.run perm (k x) (buffered s x xs) := by
  simp [Compile.run,stream,gr,Compile.absorb,space,buffered]

private theorem step_budget (n : Nat) (pos : 1 ≤ n) (y fee : ℝ≥0∞) :
    y + ((n-1 : Nat):ℝ≥0∞)*fee + fee = y+(n:ℝ≥0∞)*fee := by
  rcases n with _|n
  · omega
  · simp [Nat.cast_add,add_mul,add_assoc]

/-- Every scalar-only native program on a specified proof stream can be compared to
independent field challenges. The payoff can depend on the result and unread suffix. -/
theorem scalar_compare {A : Type} (pay : A → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1)
    (H : Nat) (δ : ℝ≥0∞) (room : H < population KeccakState) (small : correction KeccakState H ≤ 1+δ)
    (p : VerifierProgram A) (only : Scalar p) (n : Nat) (cost : VerifierProgram.CostLE 0 p n)
    (s : VerifierProgramState) (log : Edges) (gr : s.sponge.ground = none)
    (clean : ¬sharedCap log s.sponge.state) (length : log.length+n ≤ H) :
    real pay p s log ≤ ideal pay p s.stream + (n:ℝ≥0∞)*(δ+repeatCharge H) := by
  let fee := δ+repeatCharge H
  induction p generalizing n s log with
  | ret a =>
    simp only [real,Compile.run,StateT.run_pure,mean_ret,paid,Option.elim_some,ideal]
    exact le_self_add
  | fail =>
    simp only [real,Compile.run,StateT.run_pure,mean_ret,paid,Option.elim_none,ideal,zero_le]
  | grind | commit | query => exact only.elim
  | sample k ih =>
    have pos : 4 ≤ n := cost.1
    let t := duplexInput s.sponge
    let g := fun c => ideal pay (k c) s.stream
    let F := fun u => real pay (k (challengeOf u)) (sampled s u) ((t,u)::log)
    have pt (u) (ok : ¬sharedCap ((t,u)::log) u) : F u ≤ g (challengeOf u)+((n-1:Nat):ℝ≥0∞)*fee := by
      exact ih (challengeOf u) (only _) (n-1) ((cost.2 _).mono (by omega) (fun _ z => z))
        (sampled s u) ((t,u)::log) rfl ok (by simp only [List.length_cons]; omega)
    have hop := step_bound log t δ (((n-1:Nat):ℝ≥0∞)*fee) (fresh_duplex _ _ clean)
      (by omega) room small F g (fun _ => run_cap pay unit ..) (fun _ => ideal_cap pay unit ..) pt
    unfold real
    rw [sampled_run k s gr,StateT.run_bind,mean_seq,fresh_mean log t (fresh_duplex _ _ clean)]
    exact hop.trans_eq (step_budget n (by omega) _ fee)
  | read k ih =>
    have pos : 1 ≤ n := cost.1
    cases stream : s.stream with
    | nil =>
      simp [real,Compile.run,stream,StateT.run_pure,mean_ret,paid]
    | cons x xs =>
      by_cases full : s.sponge.pending.length = rateScalars
      · let t := duplexInput s.sponge
        let g := fun (_:E) => ideal pay (k x) xs
        let F := fun u => real pay (k x) (flushed s u x xs) ((t,u)::log)
        have pt (u) (ok : ¬sharedCap ((t,u)::log) u) : F u ≤ g (challengeOf u)+((n-1:Nat):ℝ≥0∞)*fee := by
          exact ih x (only _) (n-1) (cost.2 x) (flushed s u x xs) ((t,u)::log) rfl ok
            (by simp only [List.length_cons]; omega)
        have hop := step_bound log t δ (((n-1:Nat):ℝ≥0∞)*fee) (fresh_duplex _ _ clean)
          (by omega) room small F g (fun _ => run_cap pay unit ..) (fun _ => ideal_cap pay unit ..) pt
        have constant : avgE g ≤ ideal pay (k x) xs := avgE_le_of_le fun _ => le_rfl
        unfold real
        rw [flushed_run k s x xs stream gr full,StateT.run_bind,mean_seq,fresh_mean log t (fresh_duplex _ _ clean)]
        apply hop.trans
        rw [step_budget n pos _ fee]
        exact add_le_add constant le_rfl
      · have tail := ih x (only _) (n-1) (cost.2 x) (buffered s x xs) log gr clean (by omega)
        unfold real
        rw [buffered_run k s x xs stream gr full]
        exact tail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Nat.sub_le n 1)) zero_le))

theorem grand_products (depth H : Nat) (δ : ℝ≥0∞)
    (pay : E × List E × List E → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1)
    (s : VerifierProgramState) (log : Edges) (gr : s.sponge.ground = none)
    (clean : ¬sharedCap log s.sponge.state) (length : log.length+(2+gkrCost depth 0) ≤ H)
    (room : H < population KeccakState) (small : correction KeccakState H ≤ 1+δ) :
    real pay (verifyGkrGrandProducts depth) s log ≤ ideal pay (verifyGkrGrandProducts depth) s.stream +
      ((2+gkrCost depth 0 : Nat):ℝ≥0∞)*(δ+repeatCharge H) :=
  scalar_compare pay unit H δ room small _ (scalar_gkr depth) _ (costs_verifyGkrGrandProducts depth)
    s log gr clean length

end AnnexC.GkrTransfer
