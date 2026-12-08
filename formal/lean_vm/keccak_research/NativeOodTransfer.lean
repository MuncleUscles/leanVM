import NativeOodSampler

namespace AnnexC.FreshOod
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.CommitmentSelection
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

noncomputable def attempt (s : Sponge) (nonce : E) (n : Nat) : M (UInt64 × List E) := do
  let (w,t) ← absorbNonce perm s nonce
  let zs ← collect (n+1) t
  pure (w,zs)

/-- Mass on which the nonce's final duplex input is already in the log, or
the supplied budget is insufficient. Includes the native pre-flush when full. -/
noncomputable def entryException (s : Sponge) (nonce : E) (n H : Nat) (log : Edges) : ℝ≥0∞ :=
  mean ((absorb perm s nonce dsPowNonce).run log) (fun p =>
    Rom.ind (Common.forwardLookup p.2 (duplexInput p.1) ≠ none ∨ H < p.2.length+n))

/-- For an unflushed absorb with an unseen final nonce input and enough query
budget, the entry exception vanishes exactly. -/
theorem entry_zero (s : Sponge) (nonce : E) (n H : Nat) (log : Edges)
    (short : s.pending.length ≠ rateScalars)
    (fresh : Common.forwardLookup log (duplexInput {s with pending := s.pending++[(nonce,dsPowNonce)]}) = none)
    (size : log.length+n ≤ H) : entryException s nonce n H log = 0 := by
  unfold entryException
  simp only [absorb,ite_eq_right short,pure_bind,StateT.run_pure]
  unfold mean
  rw [OracleComp.tsum_prEvent_pure_mul]
  exact Rom.ind_of_not (fun h => h.elim (fun no => no fresh) (Nat.not_lt_of_ge size))

private theorem attempt_bound (s : Sponge) (nonce : E) (n H : Nat) (log : Edges)
    (pay : List E → ℝ≥0∞) (bounded : ∀ z, pay z ≤ 1) (budget : ℝ≥0∞)
    (good : ∀ (ℓ : Edges) (x : KeccakState), Common.forwardLookup ℓ x = none → ℓ.length+n ≤ H →
      blockMean n ℓ x (fun u cs => Rom.ind (powOk Whir.oodGrindingBits (Keccak.lane u 2) = true) * pay cs) ≤ budget) :
    mean ((attempt s nonce n).run log) (fun p =>
      Rom.ind (powOk Whir.oodGrindingBits p.1.1 = true) * pay p.1.2) ≤ entryException s nonce n H log + budget := by
  let start := (absorb perm s nonce dsPowNonce).run log
  let bad := fun p : Sponge × Edges => Common.forwardLookup p.2 (duplexInput p.1) ≠ none ∨ H < p.2.length+n
  let f := fun u cs => Rom.ind (powOk Whir.oodGrindingBits (Keccak.lane u 2) = true) * pay cs
  have bound (p : Sponge × Edges) : blockMean n p.2 (duplexInput p.1) f ≤ Rom.ind (bad p) + budget := by
    by_cases h : bad p
    · rw [Rom.ind_of h]
      apply le_trans _ le_self_add
      unfold blockMean mean
      calc
        _ ≤ ∑' z, Pr{let v ← (block n (duplexInput p.1)).run p.2}[v=z] * 1 := by
          apply tsum_le_tsum; intro z
          apply mul_le_mul_of_nonneg_left _ zero_le
          exact (mul_le_mul' (Rom.ind_le_one _) (bounded _)).trans_eq (one_mul 1)
        _ = _ := by simp
    · rw [Rom.ind_of_not h,zero_add]
      exact good p.2 _ (Classical.byContradiction (fun hh => h (Or.inl hh)))
        (Nat.le_of_not_gt (fun hh => h (Or.inr hh)))
  unfold attempt
  rw [source_group]
  simp only [StateT.run_bind,StateT.run_pure,mean,OracleComp.tsum_prEvent_bind_mul,OracleComp.tsum_prEvent_pure_mul]
  change (∑' p, Pr{let v ← start}[v=p] * blockMean n p.2 (duplexInput p.1) f) ≤ _
  calc
    _ ≤ ∑' p, Pr{let v ← start}[v=p] * (Rom.ind (bad p) + budget) :=
      tsum_le_tsum fun p => mul_le_mul_of_nonneg_left (bound p) zero_le
    _ = _ := by simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]; rfl

/-- Out-of-domain challenge generation in the lazy random-permutation model
at the pinned verifier. The suffix uses the native interactive experiment.
The nonce is fixed at entry; all further coordinate draws and cache hits are
included, as is any permutation to flush the sponge's queue. -/
theorem native_ood_transfer (layout : Layout) (rate n : Nat)
    (height : layout.stackLog = n+1)
    (check : List K → List E → E → VerifierProgram Unit) (input : Digest256)
    (S : Strategy) (h : List Ev) (f : StackObservation → List Ev → ℝ≥0∞)
    (bounded : ∀ r t, f r t ≤ 1) (b : ℝ≥0∞) (cert : expect S (afterCommit check layout rate input) h f ≤ b)
    (sp : Sponge) (nonce : E) (log : Edges) (H : Nat) (room : H < population KeccakState) :
    mean ((attempt sp nonce n).run log) (fun p => Rom.ind (powOk Whir.oodGrindingBits p.1.1 = true) *
      afterPoint layout rate check input S h p.1.2 f) ≤
      entryException sp nonce n H log + (correction KeccakState H ^ (n+1) *
        ((2:ℝ≥0∞)⁻¹ ^ Whir.oodGrindingBits * b) + (n:ℝ≥0∞) * repeatCharge H) := by
  let pay := fun z => afterPoint layout rate check input S h z f
  have one (z : List E) : pay z ≤ 1 := by
    unfold pay afterPoint
    exact cap _ _ _ _ 1 fun _ _ => cap _ _ _ _ 1 fun _ _ => cap _ _ _ _ 1 bounded
  apply attempt_bound sp nonce n H log pay one
  intro ℓ x fresh size
  refine (block_with_repeats n ℓ x fresh pay one).trans (add_le_add ?_ (repeat_bound n ℓ x fresh size room))
  refine (fresh_group_bound n ℓ x pay size room).trans ?_
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply mul_le_mul_of_nonneg_left _ zero_le
  rw [←height]
  exact (native_ood_uniform layout rate check input S h f).le.trans cert

end AnnexC.FreshOod
