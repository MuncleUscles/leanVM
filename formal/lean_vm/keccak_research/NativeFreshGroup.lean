import NativeFreshOod

namespace AnnexC.FreshOod
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- After the cached OOD coordinate has been squeezed, the remainder of the
point is squeezed with an empty pending queue. -/
def nextInput (u : KeccakState) := duplexInput ⟨u, [], none⟩

/-- Execute the actual grind permutation and immediately consume its cached
challenge. Any permutation (including a full pending-buffer flush) performed
by the preceding native absorb is retained in the monadic computation. -/
theorem native_grind_draw {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (s : Sponge) (nonce : E) :
    (do
      let (w,t) ← absorbNonce π s nonce
      let (c,t') ← squeeze π t
      pure (w,c,t')) =
    (do
      let a ← absorb π s nonce dsPowNonce
      let u ← π (duplexInput a)
      pure (Keccak.lane u 2, challengeOf u, (⟨u,[],none⟩ : Sponge))) := by
  simp [absorbNonce,duplex,squeeze,bind_assoc]

theorem native_tail_draw {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (u : KeccakState) :
    squeeze π ⟨u,[],none⟩ =
      (do let v ← π (nextInput u); pure (challengeOf v,(⟨v,[],none⟩ : Sponge))) := by
  simp [squeeze,duplex,nextInput]

noncomputable def uniformPoint : Nat → (List E → ℝ≥0∞) → ℝ≥0∞
  | 0, pay => pay []
  | n+1, pay => avgE fun c => uniformPoint n (fun cs => pay (c::cs))

/-- Subexpectation on paths where each remaining forward input is fresh.
The permutation log is extended at *every* step. -/
noncomputable def freshTail : Nat → Edges → KeccakState → (List E → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, pay => pay []
  | n+1, log, u, pay =>
    let x := nextInput u
    if Common.forwardLookup log x = none then
      ∑ v, forwardMass log x v * freshTail n ((x,v)::log) v (fun cs => pay (challengeOf v::cs))
    else 0

/-- Start after the nonce was absorbed, at its final duplex input x. The
first OOD coordinate and the grinding predicate use the same output state. -/
noncomputable def freshGroup (n : Nat) (log : Edges) (x : KeccakState)
    (pay : List E → ℝ≥0∞) : ℝ≥0∞ :=
  if Common.forwardLookup log x = none then
    ∑ v, forwardMass log x v * (Rom.ind (powOk Whir.oodGrindingBits (Keccak.lane v 2) = true) *
      freshTail n ((x,v)::log) v (fun cs => pay (challengeOf v::cs)))
  else 0

private theorem scale_sum {A : Type} [Fintype A] (mass f : A → ℝ≥0∞) (k : ℝ≥0∞) :
    ∑ a, mass a * (k * f a) = k * ∑ a, mass a * f a := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem fresh_tail_bound (n : Nat) (log : Edges) (u : KeccakState) (pay : List E → ℝ≥0∞)
    {H : Nat} (hlen : log.length+n ≤ H+1) (room : H < population KeccakState) :
    freshTail n log u pay ≤ correction KeccakState H ^ n * uniformPoint n pay := by
  induction n generalizing log u pay with
  | zero => simp [freshTail,uniformPoint]
  | succ n ih =>
    let x := nextInput u
    let a := correction KeccakState H
    let f := fun c => uniformPoint n (fun cs => pay (c::cs))
    by_cases fr : Common.forwardLookup log x = none
    · simp only [freshTail,show nextInput u = x from rfl,fr,ite_true]
      calc
        _ ≤ ∑ v, forwardMass log x v * (a^n * f (challengeOf v)) := by
          apply Finset.sum_le_sum
          intro v _
          apply mul_le_mul_of_nonneg_left _ zero_le
          exact ih _ _ _ (by simpa only [List.length_cons] using (show log.length+1+n ≤ H+1 by omega))
        _ = a^n * ∑ v, forwardMass log x v * f (challengeOf v) := scale_sum ..
        _ ≤ a^n * (a * avgE f) := mul_le_mul_of_nonneg_left
          (fresh_challenge log x fr (by omega) room f) zero_le
        _ = _ := by rw [pow_succ]; exact (mul_assoc ..).symm
    · simp only [freshTail,show nextInput u = x from rfl,ite_eq_right fr,zero_le]

theorem fresh_group_bound (n : Nat) (log : Edges) (x : KeccakState) (pay : List E → ℝ≥0∞)
    {H : Nat} (hlen : log.length+n ≤ H) (room : H < population KeccakState) :
    freshGroup n log x pay ≤ correction KeccakState H ^ (n+1) *
      ((2 : ℝ≥0∞)⁻¹ ^ Whir.oodGrindingBits * uniformPoint (n+1) pay) := by
  let a := correction KeccakState H
  let f := fun c => uniformPoint n (fun cs => pay (c::cs))
  let ok := fun v => Rom.ind (powOk Whir.oodGrindingBits (Keccak.lane v 2) = true)
  by_cases fr : Common.forwardLookup log x = none
  · rw [freshGroup,ite_eq_left fr]
    calc
      _ ≤ ∑ v, forwardMass log x v * (a^n * (ok v * f (challengeOf v))) := by
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ zero_le
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ zero_le
        exact fresh_tail_bound n _ _ _ (by simp only [List.length_cons]; omega) room
      _ = a^n * ∑ v, forwardMass log x v * (ok v * f (challengeOf v)) := scale_sum ..
      _ ≤ a^n * (a * ((2:ℝ≥0∞)⁻¹ ^ Whir.oodGrindingBits * avgE f)) :=
        mul_le_mul_of_nonneg_left (fresh_grind log x fr (by omega) room (by decide) f) zero_le
      _ = _ := by rw [pow_succ]; exact (mul_assoc ..).symm
  · simp only [freshGroup,ite_eq_right fr,zero_le]

end AnnexC.FreshOod
