import NativeBusRisk
namespace AnnexC.BusWalk
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

def firstWeight (width : Nat) : VerifierProgram E :=
  VerifierProgram.readScalar.bind fun _ => (VerifierProgram.grindProofOfWork width).bind fun _ =>
    VerifierProgram.sampleChallenge.bind (fun c => .ret c)

noncomputable def nativePay (vs : VerifierProgramState) (log : Edges) (y b : E) (width : Nat) (pay : E → ℝ≥0∞) :=
  mean ((Compile.run perm (firstWeight width) {vs with stream:=y::b::vs.stream}).run log)
    (fun p => p.1.elim 0 (fun r => pay r.1))

theorem native_paid (vs : VerifierProgramState) (log : Edges) (u : KeccakState)
    (y b : E) (width : Nat) (pos : width ≠ 0) (pay : E → ℝ≥0∞) :
    nativePay {vs with sponge := clean u} log y b width pay = paid log u y b width pay := by
  unfold nativePay firstWeight
  rw [bus_run perm width pos vs u y b vs.stream (fun _ c => .ret c)]
  rw [StateT.run_bind,mean_seq]
  unfold paid
  apply congrArg
  funext p
  by_cases ok : powOk width (Keccak.lane p.1 2) = true
  · simp only [ok,ite_true,Compile.run,StateT.run_pure,mean_ret,Option.elim_some,
      Rom.ind_of (show True from trivial),one_mul]
  · simp only [ite_eq_right ok,StateT.run_pure,mean_ret,Option.elim_none,Rom.ind_of_not ok,zero_mul]

def cleaned (o : Option (List E × VerifierProgramState)) :=
  o.map fun p => (p.1,{p.2 with sponge := clean p.2.sponge.state})

theorem opening_clean (vs : VerifierProgramState) (u : KeccakState) (lo hi nonce : E)
    (rest : List E) (n : Nat) :
    let start := {vs with sponge := rootSponge u lo hi,stream:=nonce::rest}
    cleaned <$> Compile.run perm (prefixProgram (n+1)) start =
      Compile.run perm (prefixProgram (n+1)) start := by
  dsimp only
  have eq := opening_run perm n vs u lo hi nonce rest (.ret)
  rw [VerifierProgram.bind_ret] at eq
  rw [eq,map_bind]
  apply congrArg (fun f => perm (nonceInput u lo hi nonce) >>= f)
  funext v
  split
  · simp only [trail_map,Compile.run,map_pure,cleaned,Option.map_some,clean]
  · simp only [map_pure,cleaned,Option.map_none]

/-- After an accepted OOD run, stream the strategy's answer and a nonce
chosen as a function of its public coordinates. Resume the actual interpreter
with its original sponge and shared permutation log. -/
noncomputable def jointPay (l : Layout) (rate : Nat) (d : Digest256) (S : Strategy)
    (h : List Ev) (nonce : List E → E) (f : StackObservation → List Ev → ℝ≥0∞)
    (p : Option (List E × VerifierProgramState) × Edges) : ℝ≥0∞ :=
  p.1.elim 0 fun r => nativePay r.2 p.2 (S.msg (atAnswer h r.1)) (nonce r.1) (bits l)
    (afterBus l rate d S h r.1 f)

theorem mean_affine {A : Type} (x : ProbComp A) (f g : A → ℝ≥0∞) (k : ℝ≥0∞) :
    mean x (fun p => k * f p + g p) = k * mean x f + mean x g := by
  unfold mean
  simp only [mul_add,tsum_add]
  congr 1
  rw [←ENNReal.tsum_mul_left]
  apply tsum_congr
  intro p
  exact mul_left_comm ..

/-- Compare the second native draw to the interactive first bus weight,
without treating the two grind nonces as independent. -/
theorem joint_step (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate : Nat) (d : Digest256) (S : Strategy) (h : List Ev) (busNonce : List E → E)
    (f : StackObservation → List Ev → ℝ≥0∞) (bounded : ∀ r t, f r t ≤ 1)
    (vs : VerifierProgramState) (u : KeccakState) (lo hi nonce : E) (rest : List E) (n : Nat)
    (log : Edges) (H : Nat) (room : H < population KeccakState)
    (fresh : Common.forwardLookup log (nonceInput u lo hi nonce) = none) (hlen : log.length+n+1 ≤ H) :
    let l := verifierLayout prog s
    let start := {vs with sponge:=rootSponge u lo hi,stream:=nonce::rest}
    let P := (Compile.run perm (prefixProgram (n+1)) start).run log
    mean P (jointPay l rate d S h busNonce f) ≤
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
  let next := jointPay l rate d S h busNonce f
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
    | none => simp [next,jointPay,old,fee,cleaned]
    | some r =>
      change nativePay {r.2 with sponge:=clean r.2.sponge.state} log' (S.msg (atAnswer h r.1))
        (busNonce r.1) (bits l) (afterBus l rate d S h r.1 f) ≤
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

end AnnexC.BusWalk
