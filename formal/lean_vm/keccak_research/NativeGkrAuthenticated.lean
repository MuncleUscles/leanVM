import NativeGkrRootOpening

namespace AnnexC.GkrTransfer.Pow.Authenticated
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open RootQueries
private def rawHeader (prog : LeanIsaProgram) (d : Digest256) (a b : Four) : OracleComp Forward KeccakState := do
  let iv ← fiatShamirIvWith RootVerifier.forwardCall (bytecodeWords prog)
  let seed ← RootVerifier.forwardCall (seedInput iv d)
  let u ← RootVerifier.forwardCall (headerInput seed a)
  RootVerifier.forwardCall (headerInput u b)

private theorem header_eq (prog : LeanIsaProgram) (d : Digest256) (a b : Four) :
    simulateQ (spec:=Forward) perm (rawHeader prog d a b) = WordHistory.drawHeader prog d a b := by
  have one (x : KeccakState) : simulateQ (spec:=Forward) perm (RootVerifier.forwardCall x) = perm x := by
    simp [RootVerifier.forwardCall]
  simp only [rawHeader,WordHistory.drawHeader,seededHeader,headerDraws,simulateQ_bind,one,fiatShamirIvWith,
    Common.simulateQ_keccak256With]


private abbrev n0 := 2^30+4

private theorem abs_bound : ∀ n st data,
    IsTotalQueryBound (absorbWith RootVerifier.forwardCall n st data) (n+1) := by
  intro n
  induction n with
  | zero =>
    intro st data
    exact ⟨by change 0<1; decide,fun _ => trivial⟩
  | succ n ih =>
    intro st data
    apply isTotalQueryBound_query_bind_iff.mpr
    exact ⟨by omega,fun u => ih u _⟩

private theorem header_budget (prog : LeanIsaProgram) (d : Digest256) (a b : Four) :
    IsTotalQueryBound (rawHeader prog d a b) n0 := by
  let data := ivData (bytecodeWords prog)
  have ih : IsTotalQueryBound (fiatShamirIvWith RootVerifier.forwardCall (bytecodeWords prog)) (2^30+1) := by
    have hash := abs_bound (data.length/rate) (Vector.replicate 25 0) data
    change IsTotalQueryBound ((absorbWith RootVerifier.forwardCall (data.length/rate) (Vector.replicate 25 0) data) >>= _) _
    apply (isTotalQueryBound_bind (n₂:=0) hash (fun _ => by trivial)).mono
    have := whole_blocks prog
    change data.length/rate ≤ 2^30 at this
    omega
  unfold rawHeader
  apply isTotalQueryBound_bind (n₁:=2^30+1) (n₂:=3) ih
  intro iv
  exact ⟨by change 0<3; decide,fun u => ⟨by change 0<2; decide,fun v => ⟨by change 0<1; decide,fun _ => trivial⟩⟩⟩

private theorem head_error (prog : LeanIsaProgram) (d : Digest256) (a b : Four) :
    mean ((WordHistory.drawHeader prog d a b).run []) (fun p => Rom.ind (¬RootSeparation.Safe p.2)) ≤ (2:ℝ≥0∞)⁻¹^190 := by
  rw [←header_eq]
  have ok : RootSeparation.Safe [] := by constructor <;> simp
  apply (RootSeparation.chance _ n0 n0 (header_budget ..) [] ok (by simp) (by rw [state_count]; norm_num [n0])).trans
  have corr : correction KeccakState n0 ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [n0])) (by finiteness)).mp
    norm_num [n0,ENNReal.toReal_div,ENNReal.toReal_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le)
  unfold RootSeparation.charge
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [n0,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv]

/-- At the pinned commitment boundary the prover may select a proof, a root
and dimensions from the entire history. Every later verifiable opening for
this root agrees with its commitment-time word except at the indicated risk. -/
theorem one_attempt (prog : LeanIsaProgram) (input : PublicInput) (a b : Four)
    (proof : KeccakState × Edges → Proof) (root : KeccakState × Edges → Digest256)
    (ht w : KeccakState × Edges → Nat) :
    mean ((WordHistory.drawHeader prog (publicInputDigest input) a b).run []) (fun p =>
      mean ((leanVmVerifier perm prog input (proof p)).run p.2) (fun z =>
        Rom.ind (RootOpening.disagrees p.2 z.2 (root p) (ht p) (w p)))) ≤
      ((2:ℝ≥0∞)⁻¹^167 + (2:ℝ≥0∞)⁻¹^180) + (2:ℝ≥0∞)⁻¹^190 := by
  let run := (WordHistory.drawHeader prog (publicInputDigest input) a b).run []
  let risk := fun p : KeccakState × Edges => Rom.ind (¬ RootSeparation.Safe p.2)
  let c := (2:ℝ≥0∞)⁻¹^167 + (2:ℝ≥0∞)⁻¹^180
  apply (mean_le run (g:=fun p => c + risk p) ?_).trans
  · unfold mean; simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]
    exact add_le_add le_rfl (head_error ..)
  · intro p hp
    by_cases ok : RootSeparation.Safe p.2
    · exact (RootOpening.verifier_openings prog input (proof p) p.2 (root p) (ht p) (w p) ok
        (RootVerifier.header_length prog _ a b p hp)).trans le_self_add
    · change _ ≤ c + Rom.ind (¬RootSeparation.Safe p.2)
      rw [Rom.ind_of ok]
      exact (mean_cap _ _ 1 (fun _ => Rom.ind_le_one _)).trans le_add_self

end AnnexC.GkrTransfer.Pow.Authenticated
