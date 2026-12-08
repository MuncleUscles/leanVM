import NativeGkrRootReplay

namespace AnnexC.GkrTransfer.Pow.FinalWord
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private abbrev Header := KeccakState × Edges
private abbrev End := Option (List Verifier.StackClaim × VerifierProgramState) × Edges
noncomputable def wrong (prog : LeanIsaProgram) (sz : Sizes) (rate : Nat) (w : Word) (cs : List Verifier.StackClaim) : Prop :=
  ∃ q ∈ LeanVM.Protocol.EndToEnd.Candidates (verifierLayout prog sz).stackLog rate
    (Whir.Params.thr0Of (verifierLayout prog sz).stackLog rate) w,
    RingOpening.allHold q cs ∧ DerivedDigest.wrongReplay prog sz q

private theorem point (prog : LeanIsaProgram) (sz : Sizes) (rate : Nat) (root : E × E)
    (shape : Nat × Nat) (old : Edges) (z : End) :
    RingBinding.ended (wrong prog sz rate (RootWord.extracted z.2 root shape)) z ≤
      RingBinding.ended (wrong prog sz rate (RootWord.extracted old root shape)) z +
      Rom.ind (RootWord.extracted old root shape ≠ RootWord.extracted z.2 root shape) := by
  by_cases same : RootWord.extracted old root shape = RootWord.extracted z.2 root shape
  · rw [same,Rom.ind_of_not (not_not_intro rfl),add_zero]
  · rw [Rom.ind_of same]
    rcases z with ⟨_|⟨cs,t⟩,l⟩
    · exact zero_le
    · exact (indE_le_one _).trans le_add_self

private abbrev limit := 2^128
private theorem numeric : 127*(2:ℝ≥0∞)⁻¹^166 + (3*repeatCharge limit + (2:ℝ≥0∞)⁻¹^225) + (2:ℝ≥0∞)⁻¹^180 ≤ (2:ℝ≥0∞)⁻¹^159 := by
  have corr : correction KeccakState limit ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [limit])) (by finiteness)).mp
    norm_num [limit,ENNReal.toReal_div,ENNReal.toReal_natCast]
  unfold repeatCharge
  apply le_trans (add_le_add (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le) le_rfl)) le_rfl)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  unfold limit
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast]

/-- Acceptance with a wrong padded Keccak replay by a qualifying candidate of
the word extracted from the *final* permutation log. Both commitment halves,
the scalar tape and all authentication paths may depend on the complete native
size-header state. No root binding or truthful opening premise is supplied. -/
theorem final_word (P : Nat) (admitted : P+4 ≤ 23) (prog : LeanIsaProgram) (sz : Sizes)
    (ht : sz.τ 5 = P+4) (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate)
    (input : PublicInput) (a b : Four) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words++b.words) = some (verifierLayout prog sz,rate))
    (valid : commitShapeOf (verifierLayout prog sz).stackLog rate = some shape)
    (hl : LayoutBounds (verifierLayout prog sz)) (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (root : Header → E × E) (tape : Header → List E) (paths : Header → List (List Opening)) :
    let l := verifierLayout prog sz
    let d := publicInputDigest input
    mean ((WordHistory.drawHeader prog d a b).run []) (fun p =>
      let halves := root p
      let st : VerifierProgramState := ⟨rootSponge p.1 halves.1 halves.2,tape p,paths p,[(digestFromHalves halves,shape)]⟩
      mean ((Compile.run perm (SignedWhir.afterRoot (l,rate) d) st).run p.2) (fun z =>
        RingBinding.ended (wrong prog sz rate (RootWord.extracted z.2 halves shape)) z)) ≤
      (2:ℝ≥0∞)⁻¹^159 := by
  let l := verifierLayout prog sz
  let d := publicInputDigest input
  let start := (WordHistory.drawHeader prog d a b).run []
  let run (p : Header) := (Compile.run perm (SignedWhir.afterRoot (l,rate) d)
    ⟨rootSponge p.1 (root p).1 (root p).2,tape p,paths p,[(digestFromHalves (root p),shape)]⟩).run p.2
  let oldPay (p : Header) := RingBinding.ended (wrong prog sz rate (RootWord.extracted p.2 (root p) shape))
  let latePay (p : Header) (z : End) := RingBinding.ended (wrong prog sz rate (RootWord.extracted z.2 (root p) shape)) z
  let drift (p : Header) (z : End) := Rom.ind (RootWord.extracted p.2 (root p) shape ≠ RootWord.extracted z.2 (root p) shape)
  change mean start (fun p => mean (run p) (latePay p)) ≤ _
  have orig : mean start (fun p => mean (run p) (oldPay p)) ≤ 127*(2:ℝ≥0∞)⁻¹^166 + (3*repeatCharge limit+(2:ℝ≥0∞)⁻¹^225) := by
    apply WordHistory.after_header_le prog d a b _ (127*(2:ℝ≥0∞)⁻¹^166)
    · intro p; apply mean_cap
      rintro ⟨_|⟨cs,t⟩,log⟩
      · exact zero_le_one
      · exact indE_le_one _
    · intro p fresh len
      dsimp only [run]
      rw [SignedWhir.same_claims]
      exact WhirClaims.root_bound prog sz P ht admitted rate adm (RootWord.extracted p.2 (root p) shape) d
        hl hh low height _ p.2 rfl fresh len ⟨fun _ => 0, fun _ => RootWord.extracted p.2 (root p) shape, fun _ => false⟩ []
  have move (p : Header) (hp : p ∈ support start) : mean (run p) (drift p) ≤ (2:ℝ≥0∞)⁻¹^180 := by
    exact RootReplay.suffix_word prog input a b (root p).1 (root p).2 (tape p) (paths p) (l,rate) shape sizes valid p hp
  have local_bound (p : Header) (hp : p ∈ support start) : mean (run p) (latePay p) ≤
      mean (run p) (oldPay p) + (2:ℝ≥0∞)⁻¹^180 := by
    have le := mean_le (run p) (f:=latePay p) (g:=fun z => oldPay p z + drift p z)
      (fun z _ => point prog sz rate (root p) shape p.2 z)
    have add : mean (run p) (fun z => oldPay p z + drift p z) = mean (run p) (oldPay p) + mean (run p) (drift p) := by
      simp only [mean,mul_add,tsum_add]
    exact (le.trans_eq add).trans (add_le_add le_rfl (move p hp))
  apply (mean_le start local_bound).trans
  unfold mean
  simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]
  exact (add_le_add orig le_rfl).trans numeric

end AnnexC.GkrTransfer.Pow.FinalWord
