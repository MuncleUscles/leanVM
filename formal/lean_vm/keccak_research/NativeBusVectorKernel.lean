import NativeBusObservedNonce

namespace AnnexC.BusVector
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection
open AnnexC.BusWalk AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

noncomputable def widthGroup (width n : Nat) (log : Edges) (x : KeccakState)
    (pay : List E → ℝ≥0∞) : ℝ≥0∞ :=
  if Common.forwardLookup log x = none then
    ∑ v, forwardMass log x v * (Rom.ind (powOk width (Keccak.lane v 2) = true) *
      freshTail n ((x,v)::log) v (fun cs => pay (challengeOf v::cs)))
  else 0

private theorem scale_sum {A : Type} [Fintype A] (mass f : A → ℝ≥0∞) (k : ℝ≥0∞) :
    ∑ a, mass a * (k * f a) = k * ∑ a, mass a * f a := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

private theorem step_zero (log : Edges) (x : KeccakState)
    (fr : Common.forwardLookup log x = none) (f : KeccakState → List E → ℝ≥0∞) :
    blockMean 0 log x f = ∑ u, forwardMass log x u * f u [challengeOf u] := by
  simp only [blockMean,block,StateT.run_bind,StateT.run_pure,mean_seq,mean_ret,fresh_mean log x fr]

private theorem step_succ (n : Nat) (log : Edges) (x : KeccakState)
    (fr : Common.forwardLookup log x = none) (f : KeccakState → List E → ℝ≥0∞) :
    blockMean (n+1) log x f = ∑ u, forwardMass log x u *
      blockMean n ((x,u)::log) (nextInput u) (fun _ cs => f u (challengeOf u::cs)) := by
  simp only [blockMean,block,StateT.run_bind,StateT.run_pure,mean_seq,mean_ret,fresh_mean log x fr]

private theorem block_compare (n : Nat) (log : Edges) (x : KeccakState)
    (fr : Common.forwardLookup log x = none)
    (f : KeccakState → List E → ℝ≥0∞) (bounded : ∀ u cs, f u cs ≤ 1) :
    blockMean n log x f ≤ (∑ u, forwardMass log x u *
      freshTail n ((x,u)::log) u (fun cs => f u (challengeOf u::cs))) + firstRepeat n log x := by
  induction n generalizing log x f with
  | zero => rw [step_zero log x fr,firstRepeat,add_zero]; rfl
  | succ n ih =>
    rw [step_succ n log x fr,firstRepeat,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro u _
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ zero_le
    let edges : Edges := (x,u)::log
    by_cases next : Common.forwardLookup edges (nextInput u) = none
    · simp only [freshTail,show (x,u)::log = edges from rfl,ite_eq_left next]
      exact ih edges (nextInput u) next _ (fun _ cs => bounded u (challengeOf u::cs))
    · simp only [freshTail,show (x,u)::log = edges from rfl,ite_eq_right next,zero_add]
      exact mean_cap _ _ 1 (fun z => bounded u (challengeOf u::z.1.2))

private theorem tail_scale (n : Nat) (log : Edges) (u : KeccakState) (a : ℝ≥0∞) (f : List E → ℝ≥0∞) :
    freshTail n log u (fun cs => a * f cs) = a * freshTail n log u f := by
  induction n generalizing log u f with
  | zero => rfl
  | succ n ih =>
    simp only [freshTail]
    split
    · simp only [ih,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
    · simp

theorem block_with_repeats (width n : Nat) (log : Edges) (x : KeccakState)
    (fr : Common.forwardLookup log x = none) (pay : List E → ℝ≥0∞) (bounded : ∀ z, pay z ≤ 1) :
    blockMean n log x (fun u cs => Rom.ind (powOk width (Keccak.lane u 2) = true) * pay cs) ≤
      widthGroup width n log x pay + firstRepeat n log x := by
  have cmp := block_compare n log x fr
    (fun u cs => Rom.ind (powOk width (Keccak.lane u 2) = true) * pay cs)
    (fun u cs => (mul_le_mul' (Rom.ind_le_one _) (bounded cs)).trans_eq (one_mul 1))
  simpa only [widthGroup,ite_eq_left fr,tail_scale] using cmp

theorem fresh_group_bound (width n : Nat) (bits_ok : width ≤ 64) (log : Edges) (x : KeccakState) (pay : List E → ℝ≥0∞)
    {H : Nat} (hlen : log.length+n ≤ H) (room : H < population KeccakState) :
    widthGroup width n log x pay ≤ correction KeccakState H ^ (n+1) *
      ((2 : ℝ≥0∞)⁻¹ ^ width * uniformPoint (n+1) pay) := by
  let a := correction KeccakState H
  let f := fun c => uniformPoint n (fun cs => pay (c::cs))
  let ok := fun v => Rom.ind (powOk width (Keccak.lane v 2) = true)
  by_cases fr : Common.forwardLookup log x = none
  · rw [widthGroup,ite_eq_left fr]
    calc
      _ ≤ ∑ v, forwardMass log x v * (a^n * (ok v * f (challengeOf v))) := by
        apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_left _ zero_le
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ zero_le
        exact fresh_tail_bound n _ _ _ (by simp only [List.length_cons]; omega) room
      _ = a^n * ∑ v, forwardMass log x v * (ok v * f (challengeOf v)) := scale_sum ..
      _ ≤ a^n * (a * ((2:ℝ≥0∞)⁻¹ ^ width * avgE f)) :=
        mul_le_mul_of_nonneg_left (fresh_grind log x fr (by omega) room bits_ok f) zero_le
      _ = _ := by rw [pow_succ]; exact (mul_assoc ..).symm
  · simp only [widthGroup,ite_eq_right fr,zero_le]


/-- The nonce draw pays the bus grind and produces the first challenge on the
same output. Later zero-rate squeezes may reuse a previous oracle input. -/
theorem block_bound (width n : Nat) (bits_ok : width ≤ 64) (log : Edges) (x : KeccakState)
    (pay : List E → ℝ≥0∞) (one : ∀ z, pay z ≤ 1) {H : Nat}
    (fresh : Common.forwardLookup log x = none) (size : log.length+n ≤ H) (room : H < population KeccakState) :
    blockMean n log x (fun u cs => Rom.ind (powOk width (Keccak.lane u 2) = true) * pay cs) ≤
      correction KeccakState H ^ (n+1) * ((2:ℝ≥0∞)⁻¹ ^ width * uniformPoint (n+1) pay) +
      (n:ℝ≥0∞) * repeatCharge H :=
  (block_with_repeats width n log x fresh pay one).trans (add_le_add
    (fresh_group_bound width n bits_ok log x pay size room) (repeat_bound n log x fresh size room))
end AnnexC.BusVector
