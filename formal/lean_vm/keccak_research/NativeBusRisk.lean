import NativeBusWeight
namespace AnnexC.BusWalk
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

theorem mean_seq {A B : Type} (a : ProbComp A) (g : A → ProbComp B) (h : B → ℝ≥0∞) :
    mean (a >>= g) h = mean a (fun z => mean (g z) h) := OracleComp.tsum_prEvent_bind_mul ..

theorem mean_map' {A B : Type} (a : ProbComp A) (g : A → B) (h : B → ℝ≥0∞) :
    mean (g <$> a) h = mean a (fun z => h (g z)) := OracleComp.tsum_prEvent_map_mul ..

theorem mean_ret {A : Type} (a : A) (h : A → ℝ≥0∞) : mean (pure a) h = h a :=
  OracleComp.tsum_prEvent_pure_mul ..

theorem mean_le {A : Type} (x : ProbComp A) {f g : A → ℝ≥0∞}
    (points : ∀ a ∈ support x, f a ≤ g a) : mean x f ≤ mean x g := by
  apply tsum_le_tsum
  intro a
  change Pr{let z ← x}[z=a] * f a ≤ Pr{let z ← x}[z=a] * g a
  by_cases ha : a ∈ support x
  · exact mul_le_mul_of_nonneg_left (points a ha) zero_le
  · have zero := (OracleComp.prEvent_eq_zero_iff x (fun z => z = a)).2
      (fun z hz e => ha (e ▸ hz))
    rw [zero,zero_mul,zero_mul]

theorem last_length (n : Nat) (log : Edges) (x : KeccakState) (p : KeccakState × Edges)
    (reachable : p ∈ support ((lastDraw n x).run log)) : p.2.length ≤ log.length+n+1 := by
  induction n generalizing log x with
  | zero => exact (forward_log log x p reachable).1
  | succ n ih =>
    simp only [lastDraw,StateT.run_bind,mem_support_bind_iff] at reachable
    obtain ⟨u,hu,rest⟩ := reachable
    have := (forward_log log x u hu).1
    have := ih u.2 (nextInput u.1) rest
    omega

theorem last_risk (n : Nat) (log : Edges) (x : KeccakState) {H : Nat}
    (fresh : Common.forwardLookup log x = none) (hlen : log.length+n+1 ≤ H) (room : H < population KeccakState) :
    mean ((lastDraw n x).run log) (fun p => risk H p.2 p.1) ≤
      ((n+1 : Nat):ℝ≥0∞) * repeatCharge H := by
  apply le_trans _ (last_collision n log x fresh (by omega) room)
  apply mean_le
  intro p hp
  have enough := (last_length n log x p hp).trans hlen
  exact Rom.ind_mono (fun e => e.elim id (fun no => False.elim (Nat.not_lt_of_ge enough no)))

theorem trail_map {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    {A B : Type} (n : Nat) (u : KeccakState) (k : List E → KeccakState → m A) (f : A → B) :
    f <$> trail π n u k = trail π n u (fun cs w => f <$> k cs w) := by
  induction n generalizing u k with
  | zero => rfl
  | succ n ih =>
    simp only [trail,map_bind]
    exact congrArg (fun g => π (nextInput u) >>= g) (funext fun v => ih v _)

noncomputable def lastTail (n : Nat) (u : KeccakState) :=
  trail perm n u (fun _ w => pure w)

theorem last_expand (n : Nat) (x : KeccakState) :
    lastDraw n x = (perm x >>= lastTail n) := by
  induction n generalizing x with
  | zero =>
    change perm x = perm x >>= pure
    simp
  | succ n ih =>
    simp only [lastDraw]
    apply congrArg (fun f => perm x >>= f)
    funext v
    exact ih (nextInput v)

theorem guard_bound {A B : Type} (a : M A) (k : A → M B) (ok : A → Bool)
    (log : Edges) (pay : B × Edges → ℝ≥0∞) :
    mean ((a >>= fun u => if ok u then some <$> k u else pure none).run log)
      (fun p => p.1.elim 0 (fun v => pay (v,p.2))) ≤ mean ((a >>= k).run log) pay := by
  rw [StateT.run_bind,StateT.run_bind,mean_seq,mean_seq]
  apply mean_le
  intro p _
  by_cases h : ok p.1 = true
  · simp only [h,ite_true,StateT.run_map,mean_map',Option.elim_some]
    rfl
  · simp only [ite_eq_right h,StateT.run_pure,mean_ret,Option.elim_none,zero_le]

/-- Rejection has zero payoff. On acceptance, retain the actual final capacity
and log for the next grind, charging upper-budget and cached paths together. -/
theorem opening_risk (vs : VerifierProgramState) (u : KeccakState) (lo hi nonce : E)
    (rest : List E) (n : Nat) (log : Edges) (H : Nat) (room : H < population KeccakState)
    (fresh : Common.forwardLookup log (nonceInput u lo hi nonce) = none)
    (hlen : log.length+n+1 ≤ H) :
    let start := {vs with sponge := rootSponge u lo hi,stream := nonce::rest}
    mean ((Compile.run perm (prefixProgram (n+1)) start).run log)
      (fun p => p.1.elim 0 (fun r => risk H p.2 r.2.sponge.state)) ≤
      ((n+1 : Nat):ℝ≥0∞) * repeatCharge H := by
  let start := {vs with sponge := rootSponge u lo hi,stream := nonce::rest}
  let x := nonceInput u lo hi nonce
  let ok := fun v => powOk Whir.oodGrindingBits (Keccak.lane v 2)
  let erase := fun o : Option (List E × VerifierProgramState) => o.map (fun p => p.2.sponge.state)
  have cut : erase <$> Compile.run perm (prefixProgram (n+1)) start =
      (perm x >>= fun v => if ok v then some <$> lastTail n v else pure none) := by
    have eq := opening_run perm n vs u lo hi nonce rest (.ret)
    rw [VerifierProgram.bind_ret] at eq
    rw [show Compile.run perm (prefixProgram (n+1)) start = _ from eq,map_bind]
    apply congrArg (fun f => perm x >>= f)
    funext v
    by_cases h : ok v = true
    · simp only [show powOk Whir.oodGrindingBits (Keccak.lane v 2) = true from h,h,ite_true,
        trail_map,lastTail,Compile.run,map_pure,erase,Option.map_some,clean]
    · simp only [ite_eq_right h,ite_eq_right (show ¬ powOk Whir.oodGrindingBits (Keccak.lane v 2) = true from h),map_pure]
      rfl
  let f := fun p : Option KeccakState × Edges => p.1.elim 0 (fun v => risk H p.2 v)
  have eq : mean ((erase <$> Compile.run perm (prefixProgram (n+1)) start).run log) f =
      mean ((Compile.run perm (prefixProgram (n+1)) start).run log)
      (fun p => p.1.elim 0 (fun r => risk H p.2 r.2.sponge.state)) := by
    rw [StateT.run_map,mean_map']
    apply congrArg
    funext p
    cases p.1 <;> rfl
  dsimp only
  rw [←eq,cut]
  apply (guard_bound (perm x) (lastTail n) ok log (fun p => risk H p.2 p.1)).trans
  rw [←last_expand]
  exact last_risk n log x fresh hlen room

end AnnexC.BusWalk
