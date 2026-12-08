import NativeGkrRingPrefix

namespace AnnexC.GkrTransfer.Pow.WhirClaims
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakGkr LeanVM.Wire
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

abbrev Captured := RingPrefix.Seen × List ColumnClaim × Verifier.StackClaim
noncomputable def capture (layout : Layout) (input : Digest256) : VerifierProgram Captured := do
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance computedBytecodeValue layout
  let evs ← tablePhase layout bus
  let pub ← publicInputPhase layout input
  let r ← keccakPhase layout evs
  let v ← RingPrefix.ring (instanceClaim evs,r)
  return (v,bus.claims ++ tableColumnClaims evs ++ pub,ood)

def claims (layout : Layout) (z : Captured) := WhirOpening.claims layout z.2.1 z.2.2 z.1.1.2 z.1.2

noncomputable def afterRoot (lr : Layout × Nat) (d : Digest256) : VerifierProgram (List Verifier.StackClaim) := do
  let z ← capture lr.1 d
  let batch := claims lr.1 z
  verifyStackedOpening lr.1.stackLog lr.2 batch
  return batch

theorem projection (layout : Layout) (d : Digest256) :
    (capture layout d).bind (fun z => .ret z.1) = RingPrefix.throughRing layout d := by
  simp only [capture,RingPrefix.throughRing,RingPrefix.ring,PostCommit.throughKeccak,stages,VerifierProgram.bind_eq,
    VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

private theorem closing_le (lr : Layout × Nat) (d : Digest256) (s : VerifierProgramState) (log : Edges)
    (event : List Verifier.StackClaim → Prop) (keep : RingPrefix.Seen → Prop)
    (implies : ∀ z, event (claims lr.1 z) → keep z.1) :
    mean ((Compile.run perm (afterRoot lr d) s).run log) (RingBinding.ended event) ≤
      real (fun z _ => indE (keep z)) (RingPrefix.throughRing lr.1 d) s log := by
  rw [← projection]
  simp only [afterRoot,real,VerifierProgram.bind_eq,VerifierProgram.pure_eq,Accepted.run_seq,StateT.run_bind,mean_seq]
  apply mean_le
  rintro ⟨_|⟨z,t⟩,next⟩ _
  · simp [StateT.run_pure,mean_ret,RingBinding.ended,paid]
  · dsimp only
    rw [StateT.run_bind,mean_seq]
    simp only [Compile.run,StateT.run_pure,mean_ret,paid,Option.elim_some]
    apply mean_cap
    rintro ⟨_|⟨u,last⟩,done⟩
    · simp [StateT.run_pure,mean_ret,RingBinding.ended]
    · simp only [StateT.run_pure,mean_ret,RingBinding.ended,Option.elim_some]
      exact indE_mono fun yes => implies z yes.2.2

/-- The selected candidate can depend on the complete accepting transcript.
It must satisfy every stack claim delivered to the real WHIR verifier. -/
theorem root_bound (prog : LeanIsaProgram) (sz : Sizes) (P : Nat) (ht : sz.τ 5 = P+4) (admitted : P+4 ≤ 23)
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate) (word : Word) (d : Digest256)
    (hl : LayoutBounds (verifierLayout prog sz)) (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128) (S : Strategy) (h : List Ev) :
    let layout := verifierLayout prog sz
    let C := LeanVM.Protocol.EndToEnd.Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) word
    mean ((Compile.run perm (afterRoot (layout,rate) d) s).run log)
      (RingBinding.ended fun cs => ∃ q ∈ C, RingOpening.allHold q cs ∧ DerivedDigest.wrongReplay prog sz q) ≤
      127*(2:ℝ≥0∞)⁻¹^166 := by
  classical
  dsimp only
  let layout := verifierLayout prog sz
  let C := LeanVM.Protocol.EndToEnd.Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) word
  obtain ⟨finite,count⟩ := Whir.Params.candidates_facts adm word
  let N := finite.toFinset
  let good := fun (q : Column layout.stackLog) (z : RingPrefix.Seen) =>
    RingOpening.allHold q (RingPrefix.keccakClaims layout z.1.2 z.2) ∧ DerivedDigest.wrongReplay prog sz q
  let keep := fun z => ∃ q ∈ C, good q z
  apply le_trans (closing_le (layout,rate) d s log _ keep ?_) ?_
  · rintro z ⟨q,hq,all,bad⟩
    exact ⟨q,hq,fun c hc => all c (RingPrefix.subclaims _ _ _ _ _ c hc),bad⟩
  · let run := (Compile.run perm (RingPrefix.throughRing layout d) s).run log
    let ev := fun (q : Column layout.stackLog) (p : Option (RingPrefix.Seen × VerifierProgramState) × Edges) =>
      ∃ z t, p.1 = some (z,t) ∧ good q z
    have one (q : Column layout.stackLog) : mean run (fun p => indE (ev q p)) ≤ (2:ℝ≥0∞)⁻¹^166 := by
      apply le_trans _ (RingPrefix.from_commitment prog sz q P ht admitted d hl hh low height s log ground fresh length S h)
      apply mean_le
      rintro ⟨_|⟨z,t⟩,next⟩ _
      · apply (indE_of_not _).le; rintro ⟨_,_,no,_⟩; cases no
      · apply indE_mono; rintro ⟨x,st,eq,ok⟩; cases Option.some.inj eq; exact ok
    have total := Candidates.expectation_union run N ev ((2:ℝ≥0∞)⁻¹^166) (fun q _ => one q)
    apply le_trans _ (le_trans total _)
    · apply mean_le
      rintro ⟨_|⟨z,t⟩,next⟩ _
      · exact zero_le
      · apply indE_mono; rintro ⟨q,inC,ok⟩
        exact ⟨q,finite.mem_toFinset.mpr inC,z,t,rfl,ok⟩
    · have size : N.card ≤ 127 := by
        change finite.toFinset.card ≤ 127
        rw [← Set.ncard_eq_toFinset_card _ finite]
        exact count.trans (CommittedSoundness.list_limit adm)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) zero_le

private abbrev limit := 2^128
private theorem numeric : 127*(2:ℝ≥0∞)⁻¹^166 + (3*repeatCharge limit + (2:ℝ≥0∞)⁻¹^225) ≤ (2:ℝ≥0∞)⁻¹^159 := by
  have corr : correction KeccakState limit ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [limit])) (by finiteness)).mp
    norm_num [limit,ENNReal.toReal_div,ENNReal.toReal_natCast]
  unfold repeatCharge
  apply le_trans (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le) le_rfl))
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  unfold limit
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast]

/-- From the first bytecode-IV query through full authenticated acceptance.
The remaining proof, opening paths and reference word may all depend on the
seed, size header and complete permutation log at the stack commitment. -/
theorem selected_after_header (P : Nat) (admitted : P+4 ≤ 23) (prog : LeanIsaProgram) (sz : Sizes)
    (ht : sz.τ 5 = P+4) (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate)
    (input : Digest256) (a b : Four) (lo hi : E) (shape : Nat × Nat)
    (hl : LayoutBounds (verifierLayout prog sz)) (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (choose : KeccakState × Edges → Word) (tape : KeccakState × Edges → List E)
    (paths : KeccakState × Edges → List (List Opening)) (S : Strategy) (h : List Ev) :
    let layout := verifierLayout prog sz
    mean ((WordHistory.drawHeader prog input a b).run []) (fun p =>
      let C := LeanVM.Protocol.EndToEnd.Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) (choose p)
      let s : VerifierProgramState := ⟨rootSponge p.1 lo hi,tape p,paths p,[(digestFromHalves (lo,hi),shape)]⟩
      mean ((Compile.run perm (afterRoot (layout,rate) input) s).run p.2) (RingBinding.ended fun cs =>
        ∃ q ∈ C, RingOpening.allHold q cs ∧ DerivedDigest.wrongReplay prog sz q)) ≤ (2:ℝ≥0∞)⁻¹^159 := by
  dsimp only
  apply le_trans (WordHistory.after_header_le prog input a b _ (127*(2:ℝ≥0∞)⁻¹^166) ?_ ?_) numeric
  · intro p; apply mean_cap
    rintro ⟨_|⟨cs,t⟩,log⟩
    · exact zero_le_one
    · exact indE_le_one _
  · intro p fresh len
    exact root_bound prog sz P ht admitted rate adm (choose p) input hl hh low height _ p.2 rfl fresh len S h

private theorem verifier_at_root (code : List K) (input : Digest256) :
    leanVmVerifierProgram code input = ((readAnnouncedSizes code).bind fun lr =>
      (commitStack lr.1.stackLog lr.2).bind fun _ => (afterRoot lr input).bind fun _ => .ret true) := by
  simp only [leanVmVerifierProgram,PostCommit.verifier_factorization,afterRoot,capture,claims,WhirOpening.claims,RingPrefix.ring,PostCommit.withClaims,
    VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

/-- With a fixed remaining proof stream and openings, the cut used by the
history-dependent game computes the original verifier Boolean, including the
tests for trailing proof data. This equality holds in the oracle monad itself. -/
theorem native_at_header (prog : LeanIsaProgram) (input : Digest256) (a b : Four) (lo hi : E)
    (tail : List E) (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words++b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape) :
    verifyWith perm (bytecodeWords prog) input ⟨a.words++b.words++lo::hi::tail,os⟩ =
      (do let v ← WordHistory.drawHeader prog input a b
          let r ← Compile.run perm (afterRoot lr input)
            ⟨rootSponge v lo hi,tail,os,[(digestFromHalves (lo,hi),shape)]⟩
          match r with
          | none => pure false
          | some (_,last) => pure (last.stream.isEmpty && last.openings.isEmpty)) := by
  simp only [verifyWith,runProof,verifier_at_root,spongeSeedWith,WordHistory.drawHeader,seededHeader,headerDraws,bind_assoc]
  congr 1; funext iv
  congr 1; funext seed
  rw [run_header perm (bytecodeWords prog) a b lr shape sizes valid seed lo hi tail os
    (fun lr => (afterRoot lr input).bind fun _ => .ret true)]
  simp only [bind_assoc,Accepted.run_seq]
  congr 1; funext u
  congr 1; funext v
  congr 1
  funext r
  rcases r with _|⟨obs,last⟩ <;> simp [Compile.run]

end AnnexC.GkrTransfer.Pow.WhirClaims
