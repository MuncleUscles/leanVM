import NativeBusVectorJoint
namespace AnnexC.BusVector
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open AnnexC.BusWalk
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem numeric_vector (m w : Nat) (height : m ≤ 30) (grind : 11 ≤ w) :
    correction KeccakState (2^128+15)^16 * (2:ℝ≥0∞)⁻¹ ^ w * ((2:ℝ≥0∞)⁻¹ ^ 120) +
      ((m:ℝ≥0∞) * repeatCharge (2^128) + 15 * repeatCharge (2^128+15)) ≤ (2:ℝ≥0∞)⁻¹ ^ 130 := by
  let c : ℝ≥0∞ := 1025 / 1024
  have small (a : Nat) (ha : a ≤ 2^128+15) : correction KeccakState a ≤ c := by
    rw [correction,state_count]
    have pos : 0 < (2^1600 - a : Nat) := Nat.sub_pos_of_lt (ha.trans_lt (by decide))
    have nonzero : (((2^1600 - a : Nat):ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) nonzero) (by dsimp [c]; finiteness)).mp
    simp only [c,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    apply (div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num)).mpr
    exact_mod_cast (show 2^1600 * 1024 ≤ 1025 * (2^1600 - a : Nat) from
      (show 2^1600 * 1024 ≤ 1025 * (2^1600 - (2^128+15) : Nat) by decide).trans
        (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left ha _)))
  have discount : (2:ℝ≥0∞)⁻¹ ^ w ≤ (2:ℝ≥0∞)⁻¹ ^ 11 :=
    pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) grind
  have price := pow_le_pow_left' (small (2^128+15) le_rfl) 16
  unfold repeatCharge
  calc
    _ ≤ c^16 * (2:ℝ≥0∞)⁻¹ ^ 11 * (2:ℝ≥0∞)⁻¹ ^ 120 +
        (30 * (c * (((2^128 + 1 : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576)) +
         15 * (c * (((2^128 + 15 + 1 : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576))) := by
      apply add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul' price discount) zero_le)
      exact add_le_add (mul_le_mul' (by exact_mod_cast height) (mul_le_mul_of_nonneg_right (small _ (by omega)) zero_le))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (small _ le_rfl) zero_le) zero_le)
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by dsimp [c]; finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by dsimp [c]; finiteness) (by dsimp [c]; finiteness),
          ENNReal.toReal_add (by dsimp [c]; finiteness) (by dsimp [c]; finiteness)]
      norm_num [c,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_inv]

/-- The real opening and every one of the sixteen bus weights use the same
lazy permutation. The verifier switches to interactive challenges at beta. -/
theorem seeded_bus_weights (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (iv : Digest256) (a b : Four) (lo hi nonce : E) (busNonce : List E → KeccakState → Edges → E)
    (rest : List E) (os : List (List Opening)) (rootShape : Nat × Nat)
    (hashes : Bytes → Option Digest256) (S : Strategy)
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S
      (rootHistory a b lo hi rootShape hashes))
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some (verifierLayout prog s,rate))
    (valid : commitShapeOf (verifierLayout prog s).stackLog rate = some rootShape)
    (log : Edges) (empty : log = []) :
    let l := verifierLayout prog s
    let d := publicInputDigest input
    let h := rootHistory a b lo hi rootShape hashes
    let C := Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (wordOf (commits h) 0)
    let bad := fun (r : StackObservation) (_ : List Ev) => indE
      (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
    let verifierPrefix := (readAnnouncedSizes (bytecodeWords prog)).bind fun lr =>
      (commitStack lr.1.stackLog lr.2).bind fun _ => prefixProgram lr.1.stackLog
    mean ((do
      let seed ← perm (seedInput iv d)
      Compile.run perm verifierPrefix ⟨⟨seed,[],none⟩,a.words ++ b.words ++ lo :: hi :: nonce :: rest,os,[]⟩).run log)
      (vectorPay l rate d S h busNonce bad) ≤ (2:ℝ≥0∞)⁻¹ ^ 130 := by
  let l := verifierLayout prog s
  let d := publicInputDigest input
  let h := rootHistory a b lo hi rootShape hashes
  let C := Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (wordOf (commits h) 0)
  let bad := fun (r : StackObservation) (_ : List Ev) => indE
    (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
  have bounded (r t) : bad r t ≤ 1 := indE_le_one _
  let pay := vectorPay l rate d S h busNonce bad
  let start := fun (u : KeccakState) =>
    (⟨rootSponge u lo hi,nonce::rest,os,[(digestFromHalves (lo,hi),rootShape)]⟩ : VerifierProgramState)
  let runPoint := fun (u : KeccakState) => Compile.run perm (prefixProgram (n+1)) (start u)
  have cap : l.stackLog ≤ 30 := stackLog_verifierLayout prog s ▸ ha.2.2.2
  have heightBound : n+1 ≤ 30 := height ▸ cap
  have room : 2^128 < population KeccakState := by
    rw [state_count]; exact Nat.pow_lt_pow_right (by decide) (by decide)
  have spacious : 2^128 + 15 < population KeccakState := by rw [state_count]; decide
  have shape := root_shape a b lo hi rootShape hashes l.stackLog rate adm valid
  have bound (p : KeccakState × Edges) (reachable : p ∈ support ((seededHeader iv d a b).run log)) :
      mean ((runPoint p.1).run p.2) pay ≤ (2:ℝ≥0∞)⁻¹ ^ 130 := by
    obtain ⟨size,lookup⟩ := seeded_log log iv d a b p reachable
    have fresh : Common.forwardLookup p.2 (nonceInput p.1 lo hi nonce) = none := by
      rw [lookup _ (nonce_tag ..),empty]; rfl
    have enough : p.2.length+n+1 ≤ 2^128 := by rw [empty,List.length_nil] at size; omega
    have zero := entry_zero (rootSponge p.1 lo hi) nonce n (2^128) p.2
      (by change 2 ≠ 4; decide) fresh (by omega)
    have old := interpreted_commitment prog s ha rate n adm height input S h shape words
      (start p.1) nonce rest rfl rfl p.2 (2^128) room
    let before := fun (p : Option (List E × VerifierProgramState) × Edges) =>
      p.1.elim 0 fun r => afterPoint l rate computedBytecodeValue d S h r.1 bad
    have first : mean ((runPoint p.1).run p.2) before ≤ (2:ℝ≥0∞)⁻¹ ^ 120 := by
      apply le_trans _ (numeric_120 n heightBound)
      change mean ((runPoint p.1).run p.2) before ≤ entryException (rootSponge p.1 lo hi) nonce n (2^128) p.2 + _ at old
      simpa only [zero,zero_add] using old
    have joint := vector_step prog s ha rate d S h busNonce bad bounded (start p.1) p.1 lo hi nonce rest n p.2
      (2^128) spacious fresh enough
    exact joint.trans ((add_le_add (mul_le_mul_of_nonneg_left first zero_le) le_rfl).trans
      (numeric_vector (n+1) (bits l) heightBound (BusFloor.bus_grind prog s)))
  let code := bytecodeWords prog
  let progPrefix := (readAnnouncedSizes code).bind fun lr =>
    (commitStack lr.1.stackLog lr.2).bind fun _ => prefixProgram lr.1.stackLog
  let actual := fun seed => Compile.run perm progPrefix
    ⟨⟨seed,[],none⟩,a.words ++ b.words ++ lo :: hi :: nonce :: rest,os,[]⟩
  have core (seed : KeccakState) : actual seed =
      (headerDraws seed a b >>= runPoint) := by
    have eq := run_header perm code a b (l,rate) rootShape sizes valid seed
      lo hi (nonce::rest) os (fun lr => prefixProgram lr.1.stackLog)
    change actual seed = (do
      let u ← perm (headerInput seed a)
      let v ← perm (headerInput u b)
      Compile.run perm (prefixProgram l.stackLog) (start v)) at eq
    rw [show l.stackLog = n+1 from height] at eq
    exact eq.trans (by simp only [headerDraws,bind_assoc,runPoint])
  change mean (((perm (seedInput iv d) >>= actual) : M _).run log) pay ≤ _
  rw [funext core]
  rw [show (perm (seedInput iv d) >>= fun seed => headerDraws seed a b >>= runPoint) =
    (seededHeader iv d a b >>= runPoint) by simp only [seededHeader,bind_assoc]]
  rw [StateT.run_bind,mean_seq]
  apply le_trans (mean_le _ (fun p hp => bound p hp))
  exact mean_cap _ _ _ fun _ => le_rfl

end AnnexC.BusVector
