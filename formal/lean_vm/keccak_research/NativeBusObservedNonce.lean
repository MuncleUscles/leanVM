import NativeBusConcrete
namespace AnnexC.BusWalk
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- The nonce chooser can read the entire opening-state permutation log and
sponge state. It returns one scalar and makes no intervening oracle calls. -/
noncomputable def observedPay (l : Layout) (rate : Nat) (d : Digest256) (S : Strategy)
    (h : List Ev) (nonce : List E → KeccakState → Edges → E) (f : StackObservation → List Ev → ℝ≥0∞)
    (p : Option (List E × VerifierProgramState) × Edges) : ℝ≥0∞ :=
  p.1.elim 0 fun r => nativePay r.2 p.2 (S.msg (atAnswer h r.1)) (nonce r.1 r.2.sponge.state p.2) (bits l)
    (afterBus l rate d S h r.1 f)

/-- Compare the second native draw to the interactive first bus weight,
without treating the two grind nonces as independent. -/
theorem observed_step (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate : Nat) (d : Digest256) (S : Strategy) (h : List Ev) (busNonce : List E → KeccakState → Edges → E)
    (f : StackObservation → List Ev → ℝ≥0∞) (bounded : ∀ r t, f r t ≤ 1)
    (vs : VerifierProgramState) (u : KeccakState) (lo hi nonce : E) (rest : List E) (n : Nat)
    (log : Edges) (H : Nat) (room : H < population KeccakState)
    (fresh : Common.forwardLookup log (nonceInput u lo hi nonce) = none) (hlen : log.length+n+1 ≤ H) :
    let l := verifierLayout prog s
    let start := {vs with sponge:=rootSponge u lo hi,stream:=nonce::rest}
    let P := (Compile.run perm (prefixProgram (n+1)) start).run log
    mean P (observedPay l rate d S h busNonce f) ≤
      correction KeccakState H * (2:ℝ≥0∞)⁻¹ ^ bits l *
        mean P (fun p => p.1.elim 0 fun r => afterPoint l rate computedBytecodeValue d S h r.1 f) +
      ((n+1 : Nat):ℝ≥0∞) * repeatCharge H := by
  let l := verifierLayout prog s
  let start := {vs with sponge:=rootSponge u lo hi,stream:=nonce::rest}
  let run := Compile.run perm (prefixProgram (n+1)) start
  let P := run.run log
  let old := fun (p : Option (List E × VerifierProgramState) × Edges) =>
    p.1.elim 0 fun r => afterPoint l rate computedBytecodeValue d S h r.1 f
  let fee := fun (p : Option (List E × VerifierProgramState) × Edges) =>
    p.1.elim 0 fun r => risk H p.2 r.2.sponge.state
  let price := correction KeccakState H * (2:ℝ≥0∞)⁻¹ ^ bits l
  let next := observedPay l rate d S h busNonce f
  have same : mean P next = mean P (fun p => next (cleaned p.1,p.2)) := by
    have eq := opening_clean vs u lo hi nonce rest n
    change cleaned <$> run = run at eq
    calc
      _ = mean ((cleaned <$> run).run log) next := by rw [eq]
      _ = _ := by rw [StateT.run_map,mean_map']
  have pt (p : Option (List E × VerifierProgramState) × Edges) :
      next (cleaned p.1,p.2) ≤ price * old p + fee p := by
    obtain ⟨o,log'⟩ := p
    cases o with
    | none => simp [next,observedPay,old,fee,cleaned]
    | some r =>
      change nativePay {r.2 with sponge:=clean r.2.sponge.state} log' (S.msg (atAnswer h r.1))
        (busNonce r.1 r.2.sponge.state log') (bits l) (afterBus l rate d S h r.1 f) ≤
          price * afterPoint l rate computedBytecodeValue d S h r.1 f + risk H log' r.2.sponge.state
      obtain ⟨loB,hiB⟩ := bus_bounds prog s ha
      rw [native_paid _ _ _ _ _ _ (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) loB))]
      rw [←avg_after_bus prog s ha rate d S h r.1 f]
      exact paid_bound _ _ _ _ _ _ hiB room _ (after_bus_cap _ _ _ _ _ _ _ bounded)
  change mean P next ≤ price * mean P old + _
  rw [same]
  apply le_trans (mean_le _ (fun p _ => pt p))
  rw [mean_affine]
  exact add_le_add le_rfl (opening_risk vs u lo hi nonce rest n log H room fresh hlen)

/-- The full-log single-choice version of the two-grind experiment. -/
theorem observed_two_grinds (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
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
      (observedPay l rate d S h busNonce bad) ≤ (2:ℝ≥0∞)⁻¹ ^ 130 := by
  let l := verifierLayout prog s
  let d := publicInputDigest input
  let h := rootHistory a b lo hi rootShape hashes
  let C := Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (wordOf (commits h) 0)
  let bad := fun (r : StackObservation) (_ : List Ev) => indE
    (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
  have bounded (r t) : bad r t ≤ 1 := indE_le_one _
  let pay := observedPay l rate d S h busNonce bad
  let start := fun (u : KeccakState) =>
    (⟨rootSponge u lo hi,nonce::rest,os,[(digestFromHalves (lo,hi),rootShape)]⟩ : VerifierProgramState)
  let runPoint := fun (u : KeccakState) => Compile.run perm (prefixProgram (n+1)) (start u)
  have cap : l.stackLog ≤ 30 := stackLog_verifierLayout prog s ▸ ha.2.2.2
  have heightBound : n+1 ≤ 30 := height ▸ cap
  have room : 2^128 < population KeccakState := by
    rw [state_count]; exact Nat.pow_lt_pow_right (by decide) (by decide)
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
    have joint := observed_step prog s ha rate d S h busNonce bad bounded (start p.1) p.1 lo hi nonce rest n p.2
      (2^128) room fresh enough
    exact joint.trans ((add_le_add (mul_le_mul_of_nonneg_left first zero_le) le_rfl).trans
      (numeric_bus (n+1) (bits l) heightBound (BusFloor.bus_grind prog s)))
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

end AnnexC.BusWalk
