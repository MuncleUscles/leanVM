import RootSoundness
import LeanVM.Protocol.EndToEnd.Front.LayoutSizes

/-! An interactive bound uniform over every layout and rate that the verifier actually reads. -/
namespace AnnexC.AnnouncedSoundness
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Compile.VerifierProgram LeanVM.Protocol.Whir.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.RootSoundness
open scoped ENNReal

theorem scale (a b : Nat) :
    (2 : ℝ≥0∞)^a * ((2 : ℝ≥0∞)⁻¹)^(a+b) = ((2 : ℝ≥0∞)⁻¹)^b := by
  rw [pow_add,←mul_assoc,←mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_pow,one_mul]

theorem err_scale (d : Nat) : errE d = (d : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹)^128 := by
  simp only [errE,card_E,Nat.cast_pow,Nat.cast_ofNat,ENNReal.inv_pow]

/-- The non-WHIR terms have numerator at most 263834 at every accepted height and rate. -/
theorem front_bound {μ rate h : Nat} (adm : Whir.Admissible μ rate) (hh : h ≤ 30) :
    oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss h + errE (24*h+940)) ≤ errE 263834 := by
  have n : (Whir.Params.listMax₀ μ rate).choose 2 * μ ≤ 262144 := Whir.Params.ood_row adm
  have ood : oodError (Whir.Params.listMax₀ μ rate) μ ≤ errE 262144 := by
    change ((_ : Nat) : ℝ≥0∞) / Fintype.card E ≤ _
    rw [div_eq_mul_inv,errE]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr n) zero_le
  have a : errE 262144 + (errE h + errE (24*h+940)) ≤ errE 263834 := by
    rw [←err_add,←err_add]
    unfold errE
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le
  exact (add_le_add ood (add_le_add (ExactZero.loss_le_union _) le_rfl)).trans a

/-- At every admissible layout the actual out-of-domain row caps the numerator at 2^18.
The 92-bit ceiling below includes both the Keccak interaction and the WHIR opening. -/
theorem uniform_bound {μ rate h : Nat} (adm : Whir.Admissible μ rate) (hh : h ≤ 30) :
    oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss h + errE (24*h+940)) +
      WhirProbability.openingError ≤ ((2 : ℝ≥0∞)⁻¹)^92 := by
  apply le_trans (add_le_add (front_bound adm hh) le_rfl)
  rw [WhirProbability.openingError,err_scale,div_eq_mul_inv,ENNReal.inv_pow,
    show ((2 : ℝ≥0∞)⁻¹)^108 = (2 : ℝ≥0∞)^20 * ((2 : ℝ≥0∞)⁻¹)^128 from (scale 20 108).symm,
    show ((2 : ℝ≥0∞)⁻¹)^92 = (2 : ℝ≥0∞)^36 * ((2 : ℝ≥0∞)⁻¹)^128 from (scale 36 92).symm,
    ←mul_assoc,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ zero_le
  norm_num

/-- The good witness must use the sizes and rate in the first eight reads of this very
transcript. It opens the word of commitment zero and every returned stack claim. -/
def good (prog : LeanIsaProgram) (z : (Layout × Nat) × StackObservation) (t : List Ev) : Prop :=
  ∃ (s : Sizes), s.Admissible prog ∧ (announce s z.1.2).map Ev.read <+: t ∧
    z.1.1 = verifierLayout prog s ∧ ∃ q ∈ Candidates (verifierLayout prog s).stackLog z.1.2
      (Whir.Params.thr0Of (verifierLayout prog s).stackLog z.1.2) (wordOf (commits t) 0),
      allHold q z.2.2 ∧ ¬DerivedDigest.wrongReplay prog s q

private theorem suffix_mono {α : Type} (P : VerifierProgram α) (S : Strategy) (h : List Ev)
    (u v : α → List Ev → ℝ≥0∞) (le : ∀ a l, u a (h++l) ≤ v a (h++l)) :
    expect S P h u ≤ expect S P h v := by
  induction P generalizing h with
  | ret a => simpa only [expect,evaluate,List.append_nil] using le a []
  | fail => rfl
  | read k ih => exact ih _ _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using le a (.read _ :: l))
  | grind bits k ih => exact ih _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using le a (.grind bits :: l))
  | commit ht w k ih => exact ih _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using le a (.commit ht w _ :: l))
  | sample k ih => exact avgE_mono (fun x => ih x _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using le a (.sample x :: l)))
  | query i ps k ih =>
    simp only [expect,evaluate]
    cases ans : answer h i ps with
    | none => exact le_rfl
    | some rows => exact ih rows _ (fun a l => by simpa only [List.append_assoc,List.cons_append,List.nil_append] using le a (.query rows :: l))

/-- The signed verifier starts on an empty transcript. The prover may choose any allowed
announcement and adapt after every challenge. Only the protocol's declared word widths
are required; no fixed stack, predetermined rate, or preselected table height is assumed. -/
theorem signed_all_of_root (capBound : ℝ≥0∞)
    (prog : LeanIsaProgram) (input : PublicInput) (W : SignedVerifier.WireProver)
    (words : ∀ l lr, (readAnnouncedSizes (bytecodeWords prog)).Reach [] l →
      (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret lr) →
      validWords lr.1 lr.2 (publicInputDigest input) W.decoded l)
    (root : ∀ (s : Sizes), s.Admissible prog → ∀ rate,
      Whir.Admissible (verifierLayout prog s).stackLog rate → ∀ h, commits h = [] →
      validWords (verifierLayout prog s) rate (publicInputDigest input) W.decoded h →
      let μ := (verifierLayout prog s).stackLog
      expect W.decoded (CommitmentSelection.withRoot computedBytecodeValue (verifierLayout prog s) rate (publicInputDigest input)) h
        (fun r t => indE (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits t) 0),
          allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)) ≤ capBound) :
    SignedVerifier.rawExpect W (fun z t => indE (¬good prog z t))
      (observed (bytecodeWords prog) (publicInputDigest input)) [] ≤ capBound := by
  apply le_trans (SignedVerifier.raw_le _ _ _ _)
  let hdr := readAnnouncedSizes (bytecodeWords prog)
  have mv := moves_readSizes (bytecodeWords prog)
  have wf : WhirProbability.shaped hdr W.decoded [] := fun _ _ _ _ _ at_ => False.elim (mv.after at_).1
  simp only [observed,VerifierProgram.bind_eq,VerifierProgram.pure_eq,expect_bind]
  apply le_of_le_of_eq (reachable_shift hdr _ [] wf _ (fun _ _ => 0) _ ?_) (by rw [expect_zero,zero_add])
  intro l lr reached ret
  rcases lr with ⟨layout,rate⟩
  obtain ⟨s,hs,valid,layoutEq,hist⟩ := readSizes_ret_sizes prog ret
  dsimp only at layoutEq valid hist
  subst layout
  obtain ⟨_,_,_,_,_,_,_,_,lo,hi⟩ := readSizes_ret ret
  have adm : Whir.Admissible (verifierLayout prog s).stackLog rate := ⟨lo,hi,valid⟩
  have real := root s hs rate adm l (mv.reach_commits reached) (words l _ reached ret)
  simp only [List.nil_append,zero_add,expect,evaluate]
  apply le_trans _ real
  apply suffix_mono
  intro z tail
  apply indE_mono
  intro fail validStack
  exact fail ⟨s,hs,⟨tail,by rw [←hist]⟩,rfl,validStack⟩

theorem signed_all_of_bound (error capBound : ℝ≥0∞) (certified : OpeningBound error)
    (bounded : ∀ {μ rate h}, Whir.Admissible μ rate → h ≤ 30 →
      oodError (Whir.Params.listMax₀ μ rate) μ + (ExactZero.loss h + errE (24*h+940)) + error ≤ capBound)
    (prog : LeanIsaProgram) (input : PublicInput) (W : SignedVerifier.WireProver)
    (words : ∀ l lr, (readAnnouncedSizes (bytecodeWords prog)).Reach [] l →
      (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret lr) →
      validWords lr.1 lr.2 (publicInputDigest input) W.decoded l) :
    SignedVerifier.rawExpect W (fun z t => indE (¬good prog z t))
      (observed (bytecodeWords prog) (publicInputDigest input)) [] ≤ capBound := by
  apply signed_all_of_root capBound prog input W words
  intro s hs rate adm h empty shaped
  let height := s.τ 5
  have low : 9 ≤ height := s.minSteps_le
  have high : height ≤ 30 := max_le (Nat.clog_le_of_le_pow (hs.2.2.1 5)) (by decide)
  have heightEq : s.τ 5 = (height-4) + 4 := (Nat.sub_add_cancel (by omega)).symm
  have real := from_root_of_bound error certified prog s (height-4) heightEq rate adm input W.decoded h empty shaped
  rw [←heightEq] at real
  exact real.trans (bounded adm high)

theorem signed_all (prog : LeanIsaProgram) (input : PublicInput) (W : SignedVerifier.WireProver)
    (words : ∀ l lr, (readAnnouncedSizes (bytecodeWords prog)).Reach [] l →
      (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret lr) →
      validWords lr.1 lr.2 (publicInputDigest input) W.decoded l) :
    SignedVerifier.rawExpect W (fun z t => indE (¬good prog z t))
      (observed (bytecodeWords prog) (publicInputDigest input)) [] ≤ ((2 : ℝ≥0∞)⁻¹)^92 :=
  signed_all_of_bound _ _ WhirProbability.real_opening uniform_bound prog input W words

end AnnexC.AnnouncedSoundness
