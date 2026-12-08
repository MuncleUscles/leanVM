import NativeCapacityRepeat

namespace AnnexC.FreshOod
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

abbrev M := StateT Edges ProbComp
noncomputable def perm (x : KeccakState) : M KeccakState := Common.lazyRandomPermutation (.forward x)

/-- Collect the requested coordinates by invoking the pinned squeeze. -/
noncomputable def collect : Nat → Sponge → M (List E)
  | 0, _ => pure []
  | n+1, s => do
    let (c,t) ← squeeze perm s
    let cs ← collect n t
    pure (c::cs)

/-- Reassociate the draws starting at the nonce's final duplex input.
The returned state is the first output, whose third lane is the grind. -/
noncomputable def block : Nat → KeccakState → M (KeccakState × List E)
  | 0, x => do
    let u ← perm x
    pure (u,[challengeOf u])
  | n+1, x => do
    let u ← perm x
    let (_,cs) ← block n (nextInput u)
    pure (u,challengeOf u::cs)

private theorem block_collect (n : Nat) (x : KeccakState) :
    block n x = (do
      let u ← perm x
      let cs ← collect n ⟨u,[],none⟩
      pure (u, challengeOf u :: cs)) := by
  induction n generalizing x with
  | zero => simp [block,collect]
  | succ n ih =>
    simp [block,collect,ih,native_tail_draw]

/-- Every starting pending-buffer length is permitted. The native absorb
performs its pre-flush when required. Holding a grinding nonce fixed, the
two programs have identical output and final permutation log. -/
theorem source_group (s : Sponge) (nonce : E) (n : Nat) :
    (do
      let (w,t) ← absorbNonce perm s nonce
      let zs ← collect (n+1) t
      pure (w,zs)) =
    (do
      let a ← absorb perm s nonce dsPowNonce
      let (u,zs) ← block n (duplexInput a)
      pure (Keccak.lane u 2,zs)) := by
  simp [collect,absorbNonce,duplex,squeeze,block_collect,bind_assoc]

noncomputable def mean {A : Type} (a : ProbComp A) (f : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z, Pr{let v ← a}[v=z] * f z

private theorem mean_pure {A : Type} (a : A) (f : A → ℝ≥0∞) :
    mean (pure a) f = f a := OracleComp.tsum_prEvent_pure_mul ..

private theorem mean_bind {A B : Type} (a : ProbComp A) (g : A → ProbComp B) (f : B → ℝ≥0∞) :
    mean (a >>= g) f = mean a (fun x => mean (g x) f) := OracleComp.tsum_prEvent_bind_mul ..

private theorem mean_le_one {A : Type} (a : ProbComp A) {f : A → ℝ≥0∞} (bounded : ∀ z, f z ≤ 1) :
    mean a f ≤ 1 := by
  calc
    _ ≤ ∑' z, Pr{let v ← a}[v=z] * 1 := tsum_le_tsum fun z =>
      mul_le_mul_of_nonneg_left (bounded z) zero_le
    _ = _ := by simp

private theorem mean_fresh (log : Edges) (x : KeccakState) (fresh : Common.forwardLookup log x = none)
    (F : KeccakState × Edges → ℝ≥0∞) :
    mean ((perm x).run log) F = ∑ u, forwardMass log x u * F (u,(x,u)::log) := by
  let base := Common.uniformAvoiding (log.map Prod.snd)
  have link : (perm x).run log = (fun u => (u,(x,u)::log)) <$> base := by
    simp only [perm,Common.lazyRandomPermutation,StateT.run,StateT.mk,fresh,base]
  have point (u : KeccakState) : forwardMass log x u = Pr{let v ← base}[v=u] := by
    change Pr{let v ← (perm x).run log}[v.1=u] = _
    rw [link,prEvent_map]
  rw [link,mean,OracleComp.tsum_prEvent_map_mul,tsum_fintype]
  simp only [point]

/-- Expected bounded payoff after the real lazy permutation's block. -/
noncomputable def blockMean (n : Nat) (log : Edges) (x : KeccakState)
    (f : KeccakState → List E → ℝ≥0∞) :=
  mean ((block n x).run log) (fun z => f z.1.1 z.1.2)

private theorem step_zero (log : Edges) (x : KeccakState)
    (fr : Common.forwardLookup log x = none) (f : KeccakState → List E → ℝ≥0∞) :
    blockMean 0 log x f = ∑ u, forwardMass log x u * f u [challengeOf u] := by
  simp only [blockMean,block,StateT.run_bind,StateT.run_pure,mean_bind,mean_pure,mean_fresh log x fr]

private theorem step_succ (n : Nat) (log : Edges) (x : KeccakState)
    (fr : Common.forwardLookup log x = none) (f : KeccakState → List E → ℝ≥0∞) :
    blockMean (n+1) log x f = ∑ u, forwardMass log x u *
      blockMean n ((x,u)::log) (nextInput u) (fun _ cs => f u (challengeOf u::cs)) := by
  simp only [blockMean,block,StateT.run_bind,StateT.run_pure,mean_bind,mean_pure,mean_fresh log x fr]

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
      exact mean_le_one _ (fun z => bounded u (challengeOf u::z.1.2))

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

theorem block_with_repeats (n : Nat) (log : Edges) (x : KeccakState)
    (fr : Common.forwardLookup log x = none) (pay : List E → ℝ≥0∞) (bounded : ∀ z, pay z ≤ 1) :
    blockMean n log x (fun u cs => Rom.ind (powOk Whir.oodGrindingBits (Keccak.lane u 2) = true) * pay cs) ≤
      freshGroup n log x pay + firstRepeat n log x := by
  have cmp := block_compare n log x fr
    (fun u cs => Rom.ind (powOk Whir.oodGrindingBits (Keccak.lane u 2) = true) * pay cs)
    (fun u cs => (mul_le_mul' (Rom.ind_le_one _) (bounded cs)).trans_eq (one_mul 1))
  simpa only [freshGroup,ite_eq_left fr,tail_scale] using cmp

end AnnexC.FreshOod
