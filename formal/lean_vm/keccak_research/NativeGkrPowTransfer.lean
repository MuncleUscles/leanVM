import NativeGkrPow

namespace AnnexC.GkrTransfer.Pow
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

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


private noncomputable def finish {A : Type} (b : Nat) (k : VerifierProgram A) (s : VerifierProgramState)
    (nonce : E) (xs : List E) (sp : Sponge) : M (Option (A × VerifierProgramState)) := do
  let u ← perm (duplexInput (nonceSponge sp nonce))
  if powOk b (Keccak.lane u 2) then Compile.run perm k (afterNonce s u xs) else pure none

private theorem finish_le {A : Type} (b : Nat) (k : VerifierProgram A) (s : VerifierProgramState)
    (nonce : E) (xs : List E) (sp : Sponge) (log : Edges) {H : Nat} (δ K : ℝ≥0∞)
    (bits : b ≤ 64) (room : H < population KeccakState) (small : correction KeccakState H ≤ 1+δ)
    (clean : ¬sharedCap log sp.state) (length : log.length ≤ H)
    (pay : A → List E → ℝ≥0∞) (unit : ∀ a stream, pay a stream ≤ 1)
    (point : ∀ u, let t := duplexInput (nonceSponge sp nonce)
      ¬sharedCap ((t,u)::log) u → real pay k (afterNonce s u xs) ((t,u)::log) ≤
        idealPow pay k xs (some (challengeOf u)) + K) :
    mean ((finish b k s nonce xs sp).run log) (paid pay) ≤
      (2:ℝ≥0∞)⁻¹^b * avgE (fun c => idealPow pay k xs (some c)) + K + (δ + repeatCharge H) := by
  let t := duplexInput (nonceSponge sp nonce)
  let F := fun u => real pay k (afterNonce s u xs) ((t,u)::log)
  have fresh := fresh_duplex (nonceSponge sp nonce) log clean
  have bound := guarded_bound log t δ K fresh length room small bits F
    (fun c => idealPow pay k xs (some c)) (fun _ => run_cap pay unit ..)
    (fun _ => idealPow_cap pay unit ..) point
  unfold finish
  rw [StateT.run_bind,mean_seq,fresh_mean log t fresh]
  apply le_trans _ bound
  apply Finset.sum_le_sum
  intro u _
  apply mul_le_mul_of_nonneg_left _ zero_le
  split <;> simp [real,F,StateT.run_pure,mean_ret,paid]

/-- Comparison for fixed proof scalars and an arbitrary earlier permutation log.
A successful grind reuses its own field challenge at the next squeeze. -/
theorem compare {A : Type} (pay : A → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1)
    (H : Nat) (δ : ℝ≥0∞) (room : H < population KeccakState) (small : correction KeccakState H ≤ 1+δ)
    (p : VerifierProgram A) (only : WithGrind p) (n : Nat) (cost : VerifierProgram.CostLE 0 p n)
    (s : VerifierProgramState) (log : Edges)
    (clean : ¬sharedCap log s.sponge.state) (length : log.length+n ≤ H) :
    real pay p s log ≤ idealPow pay p s.stream s.sponge.ground + (n:ℝ≥0∞)*(δ+repeatCharge H) := by
  let fee := δ+repeatCharge H
  induction p generalizing n s log with
  | ret a =>
    simp only [real,Compile.run,StateT.run_pure,mean_ret,paid,Option.elim_some,idealPow]
    exact le_self_add
  | fail =>
    simp only [real,Compile.run,StateT.run_pure,mean_ret,paid,Option.elim_none,idealPow,zero_le]
  | commit | query => exact only.elim
  | sample k ih =>
    have pos : 4 ≤ n := cost.1
    cases gr : s.sponge.ground with
    | some c =>
      let next := { s with sponge := { s.sponge with ground := none } }
      have tail := ih c (only c) n ((cost.2 c).mono (by omega) (fun _ h => h)) next log clean length
      simpa [idealPow,real,Compile.run,squeeze,gr,next] using tail
    | none =>
      let t := duplexInput s.sponge
      let g := fun c => idealPow pay (k c) s.stream none
      let F := fun u => real pay (k (challengeOf u)) (sampled s u) ((t,u)::log)
      have pt (u) (ok : ¬sharedCap ((t,u)::log) u) : F u ≤ g (challengeOf u)+((n-1:Nat):ℝ≥0∞)*fee := by
        exact ih (challengeOf u) (only _) (n-1) ((cost.2 _).mono (by omega) (fun _ z => z))
          (sampled s u) ((t,u)::log) ok (by simp only [List.length_cons]; omega)
      have hop := step_bound log t δ (((n-1:Nat):ℝ≥0∞)*fee) (fresh_duplex _ _ clean)
        (by omega) room small F g (fun _ => run_cap pay unit ..) (fun _ => idealPow_cap pay unit ..) pt
      simp only [idealPow]
      unfold real
      rw [sampled_run k s gr,StateT.run_bind,mean_seq,fresh_mean log t (fresh_duplex _ _ clean)]
      exact hop.trans_eq (step_budget n (by omega) _ fee)

  | read k ih =>
    have pos : 1 ≤ n := cost.1
    cases stream : s.stream with
    | nil => simp [real,Compile.run,stream,StateT.run_pure,mean_ret,paid]
    | cons x xs =>
      cases gr : s.sponge.ground with
      | some c => simp [real,Compile.run,stream,gr,StateT.run_pure,mean_ret,paid]
      | none =>
        simp only [idealPow]
        by_cases full : s.sponge.pending.length = rateScalars
        · let t := duplexInput s.sponge
          let g := fun (_:E) => idealPow pay (k x) xs none
          let F := fun u => real pay (k x) (flushed s u x xs) ((t,u)::log)
          have pt (u) (ok : ¬sharedCap ((t,u)::log) u) : F u ≤ g (challengeOf u)+((n-1:Nat):ℝ≥0∞)*fee := by
            exact ih x (only _) (n-1) (cost.2 x) (flushed s u x xs) ((t,u)::log) ok
              (by simp only [List.length_cons]; omega)
          have hop := step_bound log t δ (((n-1:Nat):ℝ≥0∞)*fee) (fresh_duplex _ _ clean)
            (by omega) room small F g (fun _ => run_cap pay unit ..) (fun _ => idealPow_cap pay unit ..) pt
          have constant : avgE g ≤ idealPow pay (k x) xs none := avgE_le_of_le fun _ => le_rfl
          unfold real
          rw [flushed_run k s x xs stream gr full,StateT.run_bind,mean_seq,fresh_mean log t (fresh_duplex _ _ clean)]
          apply hop.trans
          rw [step_budget n pos _ fee]
          exact add_le_add constant le_rfl
        · have tail := ih x (only _) (n-1) (cost.2 x) (buffered s x xs) log clean (by omega)
          unfold real
          rw [buffered_run k s x xs stream gr full]
          rw [show (buffered s x xs).sponge.ground = none from gr] at tail
          exact tail.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (Nat.sub_le n 1)) zero_le))

  | grind b k ih =>
    have pos : 5 ≤ n := cost.1
    cases stream : s.stream with
    | nil => simp [real,Compile.run,stream,StateT.run_pure,mean_ret,paid]
    | cons nonce xs =>
      cases gr : s.sponge.ground with
      | some c => simp [real,Compile.run,stream,gr,StateT.run_pure,mean_ret,paid]
      | none =>
        let base := (2:ℝ≥0∞)⁻¹^b * avgE (fun c => idealPow pay k xs (some c))
        let rest := ((n-2:Nat):ℝ≥0∞)*fee
        let live := fun (sp : Sponge) (l : Edges) => mean ((finish b k s nonce xs sp).run l) (paid pay)
        have one (sp : Sponge) (l : Edges) (ok : ¬sharedCap l sp.state)
            (len : l.length+(n-1) ≤ H) : live sp l ≤ base+rest+fee := by
          apply finish_le b k s nonce xs sp l δ rest only.1 room small ok (by omega) pay unit
          intro u t good
          apply ih only.2 (n-2) (cost.2.mono (by omega) (fun _ h => h))
            (afterNonce s u xs) ((t,u)::l) good
          simp only [List.length_cons]; omega
        have back : base + rest + fee = base+((n-1:Nat):ℝ≥0∞)*fee := by
          simpa only [show n-1-1=n-2 by omega] using step_budget (n-1) (by omega) base fee
        have trace := grind_run b k s nonce xs stream gr
        simp only [idealPow]
        unfold real
        rw [trace]
        by_cases full : s.sponge.pending.length = rateScalars
        · rw [ite_eq_left full,StateT.run_bind,mean_seq]
          let t := duplexInput s.sponge
          have fresh := fresh_duplex s.sponge log clean
          rw [fresh_mean log t fresh]
          let F := fun u => live (AnnexC.BusWalk.clean u) ((t,u)::log)
          let g := fun (_:E) => base
          have cap : base ≤ 1 := by
            simpa [idealPow,base] using idealPow_cap pay unit (.grind b k) (nonce::xs) none
          have hop := step_bound log t δ (((n-1:Nat):ℝ≥0∞)*fee) fresh (by omega) room small F g
            (fun _ => mean_cap _ _ 1 (paid_cap pay unit)) (fun _ => cap)
            (fun u good => (one (AnnexC.BusWalk.clean u) ((t,u)::log) good
              (by simp only [List.length_cons]; omega)).trans_eq back)
          exact hop.trans ((step_budget n (by omega) _ fee).le.trans
            (add_le_add (avgE_le_of_le fun _ => le_refl base) le_rfl))
        · rw [ite_eq_right full]
          exact ((one s.sponge log clean (by omega)).trans_eq back).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) zero_le))

end AnnexC.GkrTransfer.Pow
