import NativeBusHeaderRisk
import NativeBusAdaptiveBoth
namespace AnnexC.BusPrehistory
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open AnnexC.BusBeta AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open AnnexC.BusAdaptiveHeader AnnexC.HeaderRisk
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem numeric_plus_header (m w : Nat) (height : m ≤ 33) (grind : 11 ≤ w) :
    correction KeccakState (2^128+16)^17 * (2:ℝ≥0∞)⁻¹ ^ w * ((2:ℝ≥0∞)⁻¹ ^ 120) +
      ((m:ℝ≥0∞) * repeatCharge (2^128) + 16 * repeatCharge (2^128+16)) ≤ (2:ℝ≥0∞)⁻¹ ^ 130 := by
  let c : ℝ≥0∞ := 1025 / 1024
  have small (a : Nat) (ha : a ≤ 2^128+16) : correction KeccakState a ≤ c := by
    rw [correction,state_count]
    have pos : 0 < (2^1600 - a : Nat) := Nat.sub_pos_of_lt (ha.trans_lt (by decide))
    have nonzero : (((2^1600 - a : Nat):ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) nonzero) (by dsimp [c]; finiteness)).mp
    simp only [c,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    apply (div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num)).mpr
    exact_mod_cast (show 2^1600 * 1024 ≤ 1025 * (2^1600 - a : Nat) from
      (show 2^1600 * 1024 ≤ 1025 * (2^1600 - (2^128+16) : Nat) by decide).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ha _)))
  have discount : (2:ℝ≥0∞)⁻¹ ^ w ≤ (2:ℝ≥0∞)⁻¹ ^ 11 :=
    pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) grind
  have price := pow_le_pow_left' (small (2^128+16) le_rfl) 17
  unfold repeatCharge
  calc
    _ ≤ c^17 * (2:ℝ≥0∞)⁻¹ ^ 11 * (2:ℝ≥0∞)⁻¹ ^ 120 +
        (33 * (c * (((2^128 + 1 : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576)) +
         16 * (c * (((2^128 + 16 + 1 : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576))) := by
      apply add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul' price discount) zero_le)
      exact add_le_add (mul_le_mul' (by exact_mod_cast height) (mul_le_mul_of_nonneg_right (small _ (by omega)) zero_le))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (small _ le_rfl) zero_le) zero_le)
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by dsimp [c]; finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by dsimp [c]; finiteness) (by dsimp [c]; finiteness),
          ENNReal.toReal_add (by dsimp [c]; finiteness) (by dsimp [c]; finiteness)]
      norm_num [c,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_inv]

private theorem elim_cap {A : Type} (o : Option A) (f : A → ℝ≥0∞) (h : ∀ a, f a ≤ 1) : o.elim 0 f ≤ 1 := by
  cases o with
  | none => exact zero_le_one
  | some a => exact h a

private theorem pay_cap (l : Layout) (rate : Nat) (d : Digest256) (S : Strategy) (h : List Ev)
    (b : List E → KeccakState → Edges → E) (f : StackObservation → List Ev → ℝ≥0∞)
    (bounded : ∀ r t, f r t ≤ 1) (p : Option (List E × VerifierProgramState) × Edges) :
    vectorPay l rate d S h b f p ≤ 1 := by
  unfold vectorPay
  apply elim_cap
  intro r
  unfold weightsPay
  apply mean_cap
  intro q
  apply elim_cap
  intro v
  unfold afterVector
  exact cap _ _ _ _ 1 fun _ _ => cap _ _ _ _ 1 bounded

/-- The initial oracle log can be nonempty. The seed input must still be fresh, and
there must be space in the query budget for the real header and opening. -/
theorem with_prior_log (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (iv : Digest256) (a b : Four) (lo hi : E) (firstNonce : KeccakState → Edges → E) (busNonce : List E → KeccakState → Edges → E)
    (rest : List E) (os : List (List Opening)) (rootShape : Nat × Nat)
    (hashes : Bytes → Option Digest256) (S : Strategy)
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S
      (rootHistory a b lo hi rootShape hashes))
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some (verifierLayout prog s,rate))
    (valid : commitShapeOf (verifierLayout prog s).stackLog rate = some rootShape)
    (log : Edges) (seedFresh : Common.forwardLookup log (seedInput iv (publicInputDigest input)) = none)
    (budget : log.length+n+4 ≤ 2^128) :
    let l := verifierLayout prog s
    let d := publicInputDigest input
    let h := rootHistory a b lo hi rootShape hashes
    let C := Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (wordOf (commits h) 0)
    let bad := fun (r : StackObservation) (_ : List Ev) => indE
      (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
    mean ((seededStage (bytecodeWords prog) iv d a b lo hi rest os).run log) (fun p =>
      p.1.elim 0 fun r =>
        let nonce := firstNonce r.2.sponge.state p.2
        mean ((Compile.run perm (prefixProgram r.1.1.stackLog) {r.2 with stream:=nonce::r.2.stream}).run p.2)
          (vectorPay l rate d S h busNonce bad)) ≤ (2:ℝ≥0∞)⁻¹ ^ 130 := by
  let l := verifierLayout prog s
  let d := publicInputDigest input
  let h := rootHistory a b lo hi rootShape hashes
  let C := Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (wordOf (commits h) 0)
  let bad := fun (r : StackObservation) (_ : List Ev) => indE
    (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
  have bounded (r t) : bad r t ≤ 1 := indE_le_one _
  let pay := vectorPay l rate d S h busNonce bad
  let start := fun (p : KeccakState × Edges) =>
    (⟨rootSponge p.1 lo hi,(firstNonce p.1 p.2)::rest,os,[(digestFromHalves (lo,hi),rootShape)]⟩ : VerifierProgramState)
  let runPoint := fun (p : KeccakState × Edges) => Compile.run perm (prefixProgram (n+1)) (start p)
  have cap : l.stackLog ≤ 30 := stackLog_verifierLayout prog s ▸ ha.2.2.2
  have heightBound : n+1 ≤ 30 := height ▸ cap
  have room : 2^128 < population KeccakState := by
    rw [state_count]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have spacious : 2^128 + 16 < population KeccakState := by rw [state_count]; decide
  have shape := root_shape a b lo hi rootShape hashes l.stackLog rate adm valid
  let H : Nat := 2^128
  let base : ℝ≥0∞ := correction KeccakState (H+16)^17 * (2:ℝ≥0∞)⁻¹ ^ bits l * (2:ℝ≥0∞)⁻¹ ^ 120 +
    (((n+1:Nat):ℝ≥0∞) * repeatCharge H + 16 * repeatCharge (H+16))
  let hit := fun (p : KeccakState × Edges) => Common.forwardLookup p.2
    (nonceInput p.1 lo hi (firstNonce p.1 p.2)) ≠ none
  have bound (p : KeccakState × Edges) (reachable : p ∈ support ((seededHeader iv d a b).run log)) :
      mean ((runPoint p).run p.2) pay ≤ base + Rom.ind (hit p) := by
    let nonce := firstNonce p.1 p.2
    obtain ⟨size,lookup⟩ := seeded_log log iv d a b p reachable
    by_cases fresh : Common.forwardLookup p.2 (nonceInput p.1 lo hi nonce) = none
    · rw [Rom.ind_of_not (show ¬ hit p from fun t => t fresh),add_zero]
      have enough : p.2.length+n+1 ≤ 2^128 := by omega
      have zero := entry_zero (rootSponge p.1 lo hi) nonce n (2^128) p.2
        (by change 2 ≠ 4; decide) fresh (by omega)
      have old := interpreted_commitment prog s ha rate n adm height input S h shape words
        (start p) nonce rest rfl rfl p.2 (2^128) room
      let before := fun (p : Option (List E × VerifierProgramState) × Edges) =>
        p.1.elim 0 fun r => afterPoint l rate computedBytecodeValue d S h r.1 bad
      have first : mean ((runPoint p).run p.2) before ≤ (2:ℝ≥0∞)⁻¹ ^ 120 := by
        apply le_trans _ (numeric_120 n heightBound)
        change mean ((runPoint p).run p.2) before ≤ entryException (rootSponge p.1 lo hi) nonce n (2^128) p.2 + _ at old
        simpa only [zero,zero_add] using old
      have joint := vector_step prog s ha rate d S h busNonce bad bounded (start p) p.1 lo hi nonce rest n p.2
        (2^128) spacious fresh enough
      exact joint.trans (add_le_add (mul_le_mul_of_nonneg_left first zero_le) le_rfl)
    · rw [Rom.ind_of (show hit p from fresh)]
      exact (mean_cap _ pay 1 (pay_cap l rate d S h busNonce bad bounded)).trans le_add_self
  dsimp only
  rw [exact_stage (bytecodeWords prog) iv d a b (l,rate) rootShape sizes valid lo hi rest os,
      StateT.run_map,mean_map']
  let draw := (seededHeader iv d a b).run log
  calc
    _ ≤ mean draw (fun p => base + Rom.ind (hit p)) := by
      apply mean_le
      intro p hp
      change mean ((Compile.run perm (prefixProgram l.stackLog) (start p)).run p.2) pay ≤ _
      rw [show l.stackLog = n+1 from height]
      exact bound p hp
    _ = base + mean draw (fun p => Rom.ind (hit p)) := by
      unfold mean
      simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]
    _ ≤ base + 3 * repeatCharge H := add_le_add le_rfl
      (header_nonce_hit iv d a b lo hi firstNonce log seedFresh (by dsimp [H]; omega) room)
    _ = correction KeccakState (H+16)^17 * (2:ℝ≥0∞)⁻¹ ^ bits l * (2:ℝ≥0∞)⁻¹ ^ 120 +
          (((n+4:Nat):ℝ≥0∞) * repeatCharge H + 16 * repeatCharge (H+16)) := by
      dsimp only [base]; push_cast; ring
    _ ≤ _ := numeric_plus_header (n+4) (bits l) (by omega) (BusFloor.bus_grind prog s)
end AnnexC.BusPrehistory
