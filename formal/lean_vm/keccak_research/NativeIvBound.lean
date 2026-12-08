import NativeIvAbsorption
namespace AnnexC.IvHash
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open AnnexC.BusBeta AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open AnnexC.BusAdaptiveHeader AnnexC.HeaderRisk
open AnnexC.BusPrehistory
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem numeric_iv (m : Nat) (bounded : m ≤ 2^56) :
    (((m+1 : Nat):ℝ≥0∞)) * ivCharge (2^56) ≤ (2:ℝ≥0∞)⁻¹ ^ 140 := by
  have keep : correction KeccakState (2^56) ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num)) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  have count : ((m+1 : Nat):ℝ≥0∞) ≤ ((2^56+1 : Nat):ℝ≥0∞) := by exact_mod_cast Nat.add_le_add_right bounded 1
  unfold ivCharge
  calc
    _ ≤ ((2^56+1 : Nat):ℝ≥0∞) * (2 * (((2^56+1 : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 256)) :=
      mul_le_mul' count (mul_le_mul_of_nonneg_right keep zero_le)
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv]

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

theorem from_hashed_bytecode (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (a b : Four) (lo hi : E) (firstNonce : KeccakState → Edges → E) (busNonce : List E → KeccakState → Edges → E)
    (rest : List E) (os : List (List Opening)) (rootShape : Nat × Nat)
    (hashes : Bytes → Option Digest256) (S : Strategy)
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S
      (rootHistory a b lo hi rootShape hashes))
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some (verifierLayout prog s,rate))
    (valid : commitShapeOf (verifierLayout prog s).stackLog rate = some rootShape)
    (log : Edges)
    (fresh : Common.forwardLookup log (initialIvQuery (bytecodeWords prog)) = none)
    (budget : log.length+(ivData (bytecodeWords prog)).length / KeccakHash.rate ≤ 2^56) :
    let l := verifierLayout prog s
    let d := publicInputDigest input
    let h := rootHistory a b lo hi rootShape hashes
    let C := Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (wordOf (commits h) 0)
    let bad := fun (r : StackObservation) (_ : List Ev) => indE
      (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
    mean ((fiatShamirIvWith perm (bytecodeWords prog)).run log) (fun ivLog =>
      mean ((seededStage (bytecodeWords prog) ivLog.1 d a b lo hi rest os).run ivLog.2) (fun p =>
      p.1.elim 0 fun r =>
        let nonce := firstNonce r.2.sponge.state p.2
        mean ((Compile.run perm (prefixProgram r.1.1.stackLog) {r.2 with stream:=nonce::r.2.stream}).run p.2)
          (vectorPay l rate d S h busNonce bad))) ≤ (2:ℝ≥0∞)⁻¹ ^ 130 + (2:ℝ≥0∞)⁻¹ ^ 140 := by
  dsimp only
  let code := bytecodeWords prog
  let l := verifierLayout prog s
  let d := publicInputDigest input
  let h := rootHistory a b lo hi rootShape hashes
  let C := Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (wordOf (commits h) 0)
  let bad := fun (r : StackObservation) (_ : List Ev) => indE
    (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
  let W := (fiatShamirIvWith perm code).run log
  let pay := vectorPay l rate d S h busNonce bad
  let after := fun (ivLog : Digest256 × Edges) =>
    mean ((seededStage code ivLog.1 d a b lo hi rest os).run ivLog.2) (fun p =>
      p.1.elim 0 fun r =>
        let nonce := firstNonce r.2.sponge.state p.2
        mean ((Compile.run perm (prefixProgram r.1.1.stackLog) {r.2 with stream:=nonce::r.2.stream}).run p.2) pay)
  let hit := fun (q : Digest256 × Edges) => Rom.ind (Common.forwardLookup q.2 (seedInput q.1 d) ≠ none)
  have size := stackLog_verifierLayout prog s ▸ ha.2.2.2
  have bound (p : Digest256 × Edges) (hp : p ∈ support W) : after p ≤ (2:ℝ≥0∞)⁻¹ ^ 130 + hit p := by
    by_cases fr : Common.forwardLookup p.2 (seedInput p.1 d) = none
    · have hlen : p.2.length ≤ log.length + (ivData code).length / KeccakHash.rate + 1 := by
        change p ∈ support ((fiatShamirIvWith perm code).run log) at hp
        rw [iv_exact,StateT.run_map] at hp
        obtain ⟨q,hq,rfl⟩ := OracleComp.mem_support_map_peel _ _ hp
        exact (walk_length _ _ _ q hq).trans (by rw [subsequent_length])
      have enough : p.2.length+n+4 ≤ 2^128 := by
        change log.length+(ivData code).length / KeccakHash.rate ≤ 2^56 at budget
        change (verifierLayout prog s).stackLog ≤ 30 at size
        omega
      exact (with_prior_log prog s ha rate n adm height input p.1 a b lo hi firstNonce busNonce rest os rootShape
        hashes S words sizes valid p.2 fr enough).trans le_self_add
    · have one : after p ≤ 1 := by
        apply mean_cap
        intro q
        apply elim_cap
        intro r
        exact mean_cap _ pay 1 (pay_cap l rate d S h busNonce bad (fun _ _ => indE_le_one _))
      dsimp only [hit]
      rw [Rom.ind_of fr]
      exact one.trans le_add_self
  change mean W after ≤ _
  calc
    _ ≤ mean W (fun p => (2:ℝ≥0∞)⁻¹ ^ 130 + hit p) := mean_le W bound
    _ = (2:ℝ≥0∞)⁻¹ ^ 130 + mean W hit := by
      unfold mean
      simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact (iv_seed_risk code d log fresh budget (by rw [state_count]; decide)).trans
        (numeric_iv _ (Nat.le_trans (Nat.le_add_left _ _) budget))
end AnnexC.IvHash
