import NativeBusAdaptiveHeader
namespace AnnexC.BusAdaptiveHeader
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open AnnexC.BusBeta AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Both grind nonces may depend on the previously exposed permutation state and full log.
Each chooser supplies one scalar without issuing an intervening permutation query. -/
theorem adaptive_through_beta (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (iv : Digest256) (a b : Four) (lo hi : E) (firstNonce : KeccakState → Edges → E) (busNonce : List E → KeccakState → Edges → E)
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
  have bound (p : KeccakState × Edges) (reachable : p ∈ support ((seededHeader iv d a b).run log)) :
      mean ((runPoint p).run p.2) pay ≤ (2:ℝ≥0∞)⁻¹ ^ 130 := by
    let nonce := firstNonce p.1 p.2
    obtain ⟨size,lookup⟩ := seeded_log log iv d a b p reachable
    have fresh : Common.forwardLookup p.2 (nonceInput p.1 lo hi nonce) = none := by
      rw [lookup _ (nonce_tag ..),empty]; rfl
    have enough : p.2.length+n+1 ≤ 2^128 := by rw [empty,List.length_nil] at size; omega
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
    exact joint.trans ((add_le_add (mul_le_mul_of_nonneg_left first zero_le) le_rfl).trans
      (numeric_vector (n+1) (bits l) heightBound (BusFloor.bus_grind prog s)))
  dsimp only
  rw [exact_stage (bytecodeWords prog) iv d a b (l,rate) rootShape sizes valid lo hi rest os,
      StateT.run_map,mean_map']
  apply le_trans (mean_le _ (fun p hp => ?_))
  · exact mean_cap _ _ _ (fun _ => le_rfl)
  · change mean ((Compile.run perm (prefixProgram l.stackLog) (start p)).run p.2) pay ≤ _
    rw [show l.stackLog = n+1 from height]
    exact bound p hp
end AnnexC.BusAdaptiveHeader
