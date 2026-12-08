import NativeBusBetaCut
namespace AnnexC.BusBeta
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open AnnexC.BusVector
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal


open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
noncomputable def afterVector (l : Layout) (rate : Nat) (d : Digest256) (S : Strategy)
    (h : List Ev) (z : List E) (f : StackObservation → List Ev → ℝ≥0∞) (ws : List E) :=
  let t := atAnswer h z
  let y := S.msg t
  expect S (afterBeta l (ws.take 16) (ws.getD 16 0)) ((((t ++ [.read y]) ++ [.grind (bits l)]) ++ ws.map Ev.sample)) fun bus t' =>
    expect S (stages l rate (oodClaim z y) bus d) t' f

theorem uniform_bus (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate : Nat) (d : Digest256) (S : Strategy) (h : List Ev) (z : List E)
    (f : StackObservation → List Ev → ℝ≥0∞) :
    let l := verifierLayout prog s
    uniformPoint 17 (afterVector l rate d S h z f) = afterPoint l rate computedBytecodeValue d S h z f := by
  dsimp only
  unfold afterPoint
  rw [beta_grid prog s ha]
  have pos : bits (verifierLayout prog s) ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) (bus_grind prog s))
  simp only [grid, expect_bind, VerifierProgram.grindProofOfWork, pos, ite_false]
  change _ = expect S (VerifierProgram.sampleChallenges 17) _ _
  rw [uniform_samples]
  rfl

def weightsPrefix (width : Nat) := VerifierProgram.readScalar.bind (fun _ => grid width 17)

noncomputable def weightsPay (vs : VerifierProgramState) (log : Edges) (y b : E) (width : Nat)
    (pay : List E → ℝ≥0∞) :=
  mean ((Compile.run perm (weightsPrefix width) {vs with stream:=y::b::vs.stream}).run log)
    (fun p => p.1.elim 0 (fun r => pay r.1))

theorem pay_eq (vs : VerifierProgramState) (log : Edges) (u : KeccakState)
    (y b : E) (width : Nat) (pos : width ≠ 0) (pay : List E → ℝ≥0∞) :
    weightsPay {vs with sponge := clean u} log y b width pay =
    blockMean 16 log (busInput u y b) (fun v cs => Rom.ind (powOk width (Keccak.lane v 2) = true) * pay cs) := by
  let sp : Sponge := ⟨u,[(y,dsObserve)],none⟩
  let atNonce := {vs with sponge:=sp,stream:=b::vs.stream}
  have cut : Compile.run perm (weightsPrefix width) {vs with sponge:=clean u,stream:=y::b::vs.stream} =
      Compile.run perm (grid width 17) atNonce := by
    simp [weightsPrefix,VerifierProgram.readScalar,VerifierProgram.bind,Compile.run,Compile.absorb,clean,sp,atNonce,rateScalars]
  unfold weightsPay
  rw [cut,width_attempt width pos atNonce b vs.stream rfl rfl 16 log pay]
  unfold attempt
  rw [source_group]
  simp only [atNonce,sp,Compile.absorb,List.length_cons,List.length_nil,rateScalars,ite_eq_right (by decide : (1:Nat) ≠ 4),pure_bind,StateT.run_bind,StateT.run_pure,mean_seq,mean_ret]
  rfl

theorem pay_bound (vs : VerifierProgramState) (log : Edges) (u : KeccakState) (y b : E)
    (width H : Nat) (pos : width ≠ 0) (capBits : width ≤ 64) (room : H+16 < population KeccakState)
    (pay : List E → ℝ≥0∞) (one : ∀ cs, pay cs ≤ 1) :
    weightsPay {vs with sponge:=clean u} log y b width pay ≤
      correction KeccakState (H+16)^17 * (2:ℝ≥0∞)⁻¹ ^ width * uniformPoint 17 pay +
      16 * repeatCharge (H+16) + risk H log u := by
  rw [pay_eq vs log u y b width pos pay]
  by_cases bad : sharedCap log u ∨ H < log.length
  · rw [risk,Rom.ind_of bad]
    apply le_trans _ le_add_self
    exact mean_cap _ _ 1 fun p => (mul_le_mul' (Rom.ind_le_one _) (one _)).trans_eq (one_mul 1)
  · have size : log.length ≤ H := Nat.le_of_not_gt (fun hn => bad (.inr hn))
    have fresh : Common.forwardLookup log (busInput u y b) = none :=
      Classical.byContradiction fun no => bad (.inl (bus_cached log u y b no))
    rw [risk,Rom.ind_of_not bad,add_zero,mul_assoc]
    exact block_bound width 16 capBits log (busInput u y b) pay one fresh (by omega) room

/-- The nonce chooser can read the entire opening-state permutation log and
sponge state. It returns one scalar and makes no intervening oracle calls. -/
noncomputable def vectorPay (l : Layout) (rate : Nat) (d : Digest256) (S : Strategy)
    (h : List Ev) (nonce : List E → KeccakState → Edges → E) (f : StackObservation → List Ev → ℝ≥0∞)
    (p : Option (List E × VerifierProgramState) × Edges) : ℝ≥0∞ :=
  p.1.elim 0 fun r => weightsPay r.2 p.2 (S.msg (atAnswer h r.1)) (nonce r.1 r.2.sponge.state p.2) (bits l)
    (afterVector l rate d S h r.1 f)

/-- Compare the second native draw to the interactive first bus weight,
without treating the two grind nonces as independent. -/
theorem vector_step (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate : Nat) (d : Digest256) (S : Strategy) (h : List Ev) (busNonce : List E → KeccakState → Edges → E)
    (f : StackObservation → List Ev → ℝ≥0∞) (bounded : ∀ r t, f r t ≤ 1)
    (vs : VerifierProgramState) (u : KeccakState) (lo hi nonce : E) (rest : List E) (n : Nat)
    (log : Edges) (H : Nat) (room : H+16 < population KeccakState)
    (fresh : Common.forwardLookup log (nonceInput u lo hi nonce) = none) (hlen : log.length+n+1 ≤ H) :
    let l := verifierLayout prog s
    let start := {vs with sponge:=rootSponge u lo hi,stream:=nonce::rest}
    let P := (Compile.run perm (prefixProgram (n+1)) start).run log
    mean P (vectorPay l rate d S h busNonce f) ≤
      correction KeccakState (H+16)^17 * (2:ℝ≥0∞)⁻¹ ^ bits l *
        mean P (fun p => p.1.elim 0 fun r => afterPoint l rate computedBytecodeValue d S h r.1 f) +
      (((n+1 : Nat):ℝ≥0∞) * repeatCharge H + 16 * repeatCharge (H+16)) := by
  let l := verifierLayout prog s
  let start := {vs with sponge:=rootSponge u lo hi,stream:=nonce::rest}
  let run := Compile.run perm (prefixProgram (n+1)) start
  let P := run.run log
  let old := fun (p : Option (List E × VerifierProgramState) × Edges) =>
    p.1.elim 0 fun r => afterPoint l rate computedBytecodeValue d S h r.1 f
  let fee := fun (p : Option (List E × VerifierProgramState) × Edges) =>
    p.1.elim 0 fun r => risk H p.2 r.2.sponge.state
  let price := correction KeccakState (H+16)^17 * (2:ℝ≥0∞)⁻¹ ^ bits l
  let extra : ℝ≥0∞ := 16 * repeatCharge (H+16)
  let next := vectorPay l rate d S h busNonce f
  have same : mean P next = mean P (fun p => next (cleaned p.1,p.2)) := by
    have eq := opening_clean vs u lo hi nonce rest n
    change cleaned <$> run = run at eq
    calc
      _ = mean ((cleaned <$> run).run log) next := by rw [eq]
      _ = _ := by rw [StateT.run_map,mean_map']
  have pt (p : Option (List E × VerifierProgramState) × Edges) :
      next (cleaned p.1,p.2) ≤ price * old p + (fee p + extra) := by
    obtain ⟨o,log'⟩ := p
    cases o with
    | none => simp [next,vectorPay,old,fee,cleaned]
    | some r =>
      change weightsPay {r.2 with sponge:=clean r.2.sponge.state} log' (S.msg (atAnswer h r.1))
        (busNonce r.1 r.2.sponge.state log') (bits l) (afterVector l rate d S h r.1 f) ≤
          price * afterPoint l rate computedBytecodeValue d S h r.1 f + (risk H log' r.2.sponge.state + extra)
      obtain ⟨loB,hiB⟩ := bus_bounds prog s ha
      rw [←uniform_bus prog s ha rate d S h r.1 f]
      have boundedVec (cs : List E) : afterVector l rate d S h r.1 f cs ≤ 1 := by
        unfold afterVector
        exact cap _ _ _ _ 1 fun _ _ => cap _ _ _ _ 1 bounded
      have actual := pay_bound r.2 log' r.2.sponge.state (S.msg (atAnswer h r.1))
        (busNonce r.1 r.2.sponge.state log') (bits l) H (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) loB))
        hiB room _ boundedVec
      simpa only [price,extra,add_assoc,add_comm (16 * repeatCharge (H+16))] using actual
  change mean P next ≤ price * mean P old + _
  rw [same]
  apply le_trans (mean_le _ (fun p _ => pt p))
  rw [mean_affine]
  have shifted : mean P (fun p => fee p + extra) = mean P fee + extra := by
    unfold mean
    simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]
  rw [shifted]
  exact add_le_add le_rfl (add_le_add (opening_risk vs u lo hi nonce rest n log H
    (lt_trans (by omega) room) fresh hlen) le_rfl)


theorem numeric_vector (m w : Nat) (height : m ≤ 30) (grind : 11 ≤ w) :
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
        (30 * (c * (((2^128 + 1 : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576)) +
         16 * (c * (((2^128 + 16 + 1 : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576))) := by
      apply add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul' price discount) zero_le)
      exact add_le_add (mul_le_mul' (by exact_mod_cast height) (mul_le_mul_of_nonneg_right (small _ (by omega)) zero_le))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (small _ le_rfl) zero_le) zero_le)
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by dsimp [c]; finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by dsimp [c]; finiteness) (by dsimp [c]; finiteness),
          ENNReal.toReal_add (by dsimp [c]; finiteness) (by dsimp [c]; finiteness)]
      norm_num [c,ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_mul,ENNReal.toReal_inv]

/-- The real opening and all sixteen bus weights and beta use the same
lazy permutation. The verifier switches to interactive challenges at the GKR grand-product proof. -/
theorem seeded_through_beta (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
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
  have spacious : 2^128 + 16 < population KeccakState := by rw [state_count]; decide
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


end AnnexC.BusBeta
