import NativeBusVectorPay
namespace AnnexC.BusVector
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open AnnexC.BusWalk AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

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
    (log : Edges) (H : Nat) (room : H+15 < population KeccakState)
    (fresh : Common.forwardLookup log (nonceInput u lo hi nonce) = none) (hlen : log.length+n+1 ≤ H) :
    let l := verifierLayout prog s
    let start := {vs with sponge:=rootSponge u lo hi,stream:=nonce::rest}
    let P := (Compile.run perm (prefixProgram (n+1)) start).run log
    mean P (vectorPay l rate d S h busNonce f) ≤
      correction KeccakState (H+15)^16 * (2:ℝ≥0∞)⁻¹ ^ bits l *
        mean P (fun p => p.1.elim 0 fun r => afterPoint l rate computedBytecodeValue d S h r.1 f) +
      (((n+1 : Nat):ℝ≥0∞) * repeatCharge H + 15 * repeatCharge (H+15)) := by
  let l := verifierLayout prog s
  let start := {vs with sponge:=rootSponge u lo hi,stream:=nonce::rest}
  let run := Compile.run perm (prefixProgram (n+1)) start
  let P := run.run log
  let old := fun (p : Option (List E × VerifierProgramState) × Edges) =>
    p.1.elim 0 fun r => afterPoint l rate computedBytecodeValue d S h r.1 f
  let fee := fun (p : Option (List E × VerifierProgramState) × Edges) =>
    p.1.elim 0 fun r => risk H p.2 r.2.sponge.state
  let price := correction KeccakState (H+15)^16 * (2:ℝ≥0∞)⁻¹ ^ bits l
  let extra : ℝ≥0∞ := 15 * repeatCharge (H+15)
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
      simpa only [price,extra,add_assoc,add_comm (15 * repeatCharge (H+15))] using actual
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


end AnnexC.BusVector
