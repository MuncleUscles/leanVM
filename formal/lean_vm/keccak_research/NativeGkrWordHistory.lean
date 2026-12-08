import NativeGkrCandidates

namespace AnnexC.GkrTransfer.Pow.WordHistory
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakGkr
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- The suffix actually checked after the stack commitment, recording the
Keccak observation only after ring switching and WHIR return. -/
noncomputable def afterRoot (lr : Layout × Nat) (d : Digest256) : VerifierProgram Observations := do
  let z ← PostCommit.withClaims lr.1 d
  Accepted.finish (lr,z)
  return z.2.2

noncomputable def success (event : Observations → Prop) (r : Option (Observations × VerifierProgramState) × Edges) :=
  r.1.elim 0 (fun z => indE (z.2.stream.isEmpty = true ∧ z.2.openings.isEmpty = true ∧ event z.1))

theorem afterRoot_le (lr : Layout × Nat) (input : Digest256) (s : VerifierProgramState) (log : Edges)
    (event : Observations → Prop) :
    mean ((Compile.run perm (afterRoot lr input) s).run log) (success event) ≤
      real (fun z _ => indE (event z)) (PostCommit.throughKeccak lr.1 input) s log := by
  rw [← PostCommit.projection lr.1 input]
  simp only [afterRoot,VerifierProgram.bind_eq,VerifierProgram.pure_eq,real,Accepted.run_seq,StateT.run_bind,mean_seq]
  apply mean_le
  rintro ⟨_|⟨z,t⟩,l⟩ _
  · simp [StateT.run_pure,mean_ret,success,paid]
  · dsimp only
    rw [StateT.run_bind,mean_seq]
    simp only [Compile.run,StateT.run_pure,mean_ret,paid,Option.elim_some]
    apply mean_cap
    rintro ⟨_|⟨u,last⟩,next⟩
    · simp [StateT.run_pure,mean_ret,success]
    · simp only [StateT.run_pure,mean_ret,success,Option.elim_some]
      exact indE_mono fun yes => yes.2.2

/-- A reference word and the remaining proof are fixed only at this entry.
Both may depend on the complete incoming permutation log. -/
theorem list_from_root (P : Nat) (admitted : P+4 ≤ 23) (prog : LeanIsaProgram) (sz : Sizes)
    (ht : sz.τ 5 = P+4) (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate)
    (input : Digest256) (hl : LayoutBounds (verifierLayout prog sz))
    (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (W : Word) (S : Strategy) (h : List Ev) :
    let l := verifierLayout prog sz
    let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) W
    mean ((Compile.run perm (afterRoot (l,rate) input) s).run log)
      (success fun z => ∃ q ∈ C, openings (P+4) (qkOf l q) z.2 ∧ DerivedDigest.wrongReplay prog sz q) ≤
      (2:ℝ≥0∞)⁻¹^146 := by
  classical
  dsimp only
  let l := verifierLayout prog sz
  let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) W
  obtain ⟨fin,card⟩ := Whir.Params.candidates_facts adm W
  let N := fin.toFinset
  let run := (Compile.run perm (PostCommit.throughKeccak l input) s).run log
  let ev := fun (q : Column l.stackLog) (p : Option (Observations × VerifierProgramState) × Edges) =>
    ∃ z t, p.1 = some (z,t) ∧ openings (P+4) (qkOf l q) z.2 ∧ DerivedDigest.wrongReplay prog sz q
  have one (q : Column l.stackLog) : mean run (fun p => indE (ev q p)) ≤ (2:ℝ≥0∞)⁻¹^153 := by
    let c := qkOf l q
    let bad := fun z : Observations => openings (P+4) c z.2 ∧ ¬PublicStatement.holds (P+4) c z.1.1 z.1.2
    have round : real (fun z _ => indE (bad z)) (PostCommit.throughKeccak l input) s log ≤ (2:ℝ≥0∞)⁻¹^153 := by
      apply PostCommit.transfer l input hl low height bad _ s log ground fresh length S h
      intro bus hf T hist
      apply (native_equations P c l bus input hh hf T hist).trans
      apply ENNReal.div_le_div_right
      exact_mod_cast (show 25*(P+4)+938 ≤ 1513 by omega)
    apply le_trans _ round
    apply mean_le
    rintro ⟨_|⟨z,t⟩,next⟩ _
    · apply (indE_of_not _).le
      rintro ⟨_,_,no,_⟩; cases no
    · apply indE_mono
      rintro ⟨x,st,eq,op,wrong⟩
      cases Option.some.inj eq
      exact ⟨op,fun good => DerivedDigest.invalid_of_wrong_replay prog sz q wrong (ht.symm ▸ good.2)⟩
  apply (afterRoot_le (l,rate) input s log _).trans
  have both := Candidates.expectation_union run N ev ((2:ℝ≥0∞)⁻¹^153) (fun q _ => one q)
  apply le_trans _ (le_trans both _)
  · apply mean_le
    rintro ⟨_|⟨z,t⟩,next⟩ _
    · exact zero_le
    · apply indE_mono
      rintro ⟨q,hq,op,bad⟩
      exact ⟨q,fin.mem_toFinset.mpr hq,z,t,rfl,op,bad⟩
  · have cutoff : N.card ≤ 127 := by
      change fin.toFinset.card ≤ 127
      rw [← Set.ncard_eq_toFinset_card _ fin]
      exact card.trans (CommittedSoundness.list_limit adm)
    apply (mul_le_mul_of_nonneg_right (show (N.card:ℝ≥0∞) ≤ 127 by exact_mod_cast cutoff) zero_le).trans
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv]

noncomputable def drawHeader (prog : LeanIsaProgram) (input : Digest256) (a b : Four) : M KeccakState := do
  let iv ← fiatShamirIvWith perm (bytecodeWords prog)
  seededHeader iv input a b

private abbrev limit := 2^128

private theorem offset {A : Type} (x : ProbComp A) (f : A → ℝ≥0∞) (b : ℝ≥0∞) :
    mean x (fun p => b+f p) = b + mean x f := by
  unfold mean
  simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]

private theorem prelength (prog : LeanIsaProgram) (p : Digest256 × Edges)
    (reachable : p ∈ support ((fiatShamirIvWith perm (bytecodeWords prog)).run [])) : p.2.length ≤ 2^30+1 := by
  have cap := whole_blocks prog
  rw [iv_exact,StateT.run_map] at reachable
  obtain ⟨q,hq,rfl⟩ := OracleComp.mem_support_map_peel _ _ reachable
  refine (walk_length _ _ _ q hq).trans ?_
  rw [subsequent_length]; simp only [List.length_nil,Nat.zero_add]; omega

private theorem header_length (prog : LeanIsaProgram) (input : Digest256) (a b : Four)
    (p : KeccakState × Edges) (seen : p ∈ support ((drawHeader prog input a b).run [])) : p.2.length ≤ limit := by
  simp only [drawHeader,StateT.run_bind,mem_support_bind_iff] at seen
  obtain ⟨iv,seen1,seen2⟩ := seen
  have h := (seeded_log iv.2 iv.1 input a b p seen2).1
  have n := prelength prog iv seen1
  unfold limit; omega

private theorem header_risk (prog : LeanIsaProgram) (input : Digest256) (a b : Four) :
    mean ((drawHeader prog input a b).run []) (fun p => Rom.ind (sharedCap p.2 p.1)) ≤
      3 * repeatCharge limit + (2:ℝ≥0∞)⁻¹^225 := by
  let W := (fiatShamirIvWith perm (bytecodeWords prog)).run []
  let hit := fun (p : Digest256 × Edges) => Rom.ind (Common.forwardLookup p.2 (seedInput p.1 input) ≠ none)
  rw [drawHeader,StateT.run_bind,mean_seq]
  apply le_trans (mean_le W (g:=fun p => 3*repeatCharge limit+hit p) ?_) ?_
  · intro p seen
    by_cases fr : Common.forwardLookup p.2 (seedInput p.1 input) = none
    · rw [show hit p = 0 from Rom.ind_of_not (by simp [fr]),add_zero,HeaderRisk.header_walk]
      apply HeaderRisk.bounded_walk
      · intro f hf u
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
        rcases hf with rfl | rfl <;> exact Rom.capOf_duplexInput _
      · exact fr
      · have len := prelength prog p seen
        change p.2.length+2 ≤ limit
        unfold limit; omega
      · rw [state_count]; decide
    · rw [show hit p = 1 from Rom.ind_of fr]
      exact (mean_cap _ _ 1 (fun _ => Rom.ind_le_one _)).trans le_add_self
  · rw [offset W hit]
    exact add_le_add le_rfl (IvDistribution.native_seed225 prog input)

/-- Lift a bound proved at each fresh stack-commitment entry to the run
from the first bytecode-IV query. The continuation may use the whole log. -/
theorem after_header_le (prog : LeanIsaProgram) (input : Digest256) (a b : Four)
    (pay : KeccakState × Edges → ℝ≥0∞) (bound : ℝ≥0∞) (unit : ∀ p, pay p ≤ 1)
    (localBound : ∀ p : KeccakState × Edges, ¬sharedCap p.2 p.1 → p.2.length ≤ 2^128 → pay p ≤ bound) :
    mean ((drawHeader prog input a b).run []) pay ≤ bound + (3*repeatCharge (2^128) + (2:ℝ≥0∞)⁻¹^225) := by
  let run := (drawHeader prog input a b).run []
  let risk := fun (p : KeccakState × Edges) => Rom.ind (sharedCap p.2 p.1)
  apply le_trans (mean_le run (g:=fun p => bound+risk p) ?_) ?_
  · intro p seen
    by_cases shared : sharedCap p.2 p.1
    · rw [show risk p = 1 from Rom.ind_of shared]
      exact (unit p).trans le_add_self
    · rw [show risk p = 0 from Rom.ind_of_not shared,add_zero]
      exact localBound p shared (header_length prog input a b p seen)
  · rw [offset run risk]
    exact add_le_add le_rfl (header_risk prog input a b)

private theorem numeric : (2:ℝ≥0∞)⁻¹^146 + (3*repeatCharge limit + (2:ℝ≥0∞)⁻¹^225) ≤ (2:ℝ≥0∞)⁻¹^145 := by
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

/-- Word, remaining scalars and Merkle paths may depend on the entire seed
and size-header oracle transcript. The root halves themselves were supplied
with the header. Each continuation runs the fixed native suffix once. -/
theorem selected_after_header (P : Nat) (admitted : P+4 ≤ 23) (prog : LeanIsaProgram) (sz : Sizes)
    (ht : sz.τ 5 = P+4) (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate)
    (input : Digest256) (a b : Four) (lo hi : E) (shape : Nat × Nat)
    (hl : LayoutBounds (verifierLayout prog sz)) (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (choose : KeccakState × Edges → Word) (tape : KeccakState × Edges → List E)
    (paths : KeccakState × Edges → List (List Opening)) (S : Strategy) (h : List Ev) :
    let l := verifierLayout prog sz
    mean ((drawHeader prog input a b).run []) (fun p =>
      let C := LeanVM.Protocol.EndToEnd.Candidates l.stackLog rate (Whir.Params.thr0Of l.stackLog rate) (choose p)
      let s : VerifierProgramState := ⟨rootSponge p.1 lo hi,tape p,paths p,[(digestFromHalves (lo,hi),shape)]⟩
      mean ((Compile.run perm (afterRoot (l,rate) input) s).run p.2) (success fun z =>
        ∃ q ∈ C, openings (P+4) (qkOf l q) z.2 ∧ DerivedDigest.wrongReplay prog sz q)) ≤ (2:ℝ≥0∞)⁻¹^145 := by
  dsimp only
  let B := (drawHeader prog input a b).run []
  let risk := fun (p : KeccakState × Edges) => Rom.ind (sharedCap p.2 p.1)
  apply le_trans (mean_le B (g:=fun p => (2:ℝ≥0∞)⁻¹^146+risk p) ?_) ?_
  · intro p seen
    by_cases bad : sharedCap p.2 p.1
    · rw [show risk p = 1 from Rom.ind_of bad]
      apply le_trans _ le_add_self
      apply mean_cap
      rintro ⟨_|⟨z,t⟩,log⟩
      · exact zero_le_one
      · exact indE_le_one _
    · rw [show risk p = 0 from Rom.ind_of_not bad,add_zero]
      exact list_from_root P admitted prog sz ht rate adm input hl hh low height _ p.2 rfl bad
        (header_length prog input a b p seen) (choose p) S h
  · rw [offset B risk]
    exact (add_le_add le_rfl (header_risk prog input a b)).trans numeric

private theorem verifier_at_root (code : List K) (input : Digest256) :
    leanVmVerifierProgram code input = ((readAnnouncedSizes code).bind fun lr =>
      (commitStack lr.1.stackLog lr.2).bind fun _ => (afterRoot lr input).bind fun _ => .ret true) := by
  simp only [leanVmVerifierProgram,PostCommit.verifier_factorization,afterRoot,Accepted.finish,
    VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

/-- With a fixed remaining proof stream and openings, the cut used by the
history-dependent game computes the original verifier Boolean, including the
tests for trailing proof data. This equality holds in the oracle monad itself. -/
theorem native_at_header (prog : LeanIsaProgram) (input : Digest256) (a b : Four) (lo hi : E)
    (tail : List E) (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words++b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape) :
    verifyWith perm (bytecodeWords prog) input ⟨a.words++b.words++lo::hi::tail,os⟩ =
      (do let v ← drawHeader prog input a b
          let r ← Compile.run perm (afterRoot lr input)
            ⟨rootSponge v lo hi,tail,os,[(digestFromHalves (lo,hi),shape)]⟩
          match r with
          | none => pure false
          | some (_,last) => pure (last.stream.isEmpty && last.openings.isEmpty)) := by
  simp only [verifyWith,runProof,verifier_at_root,spongeSeedWith,drawHeader,seededHeader,headerDraws,bind_assoc]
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

end AnnexC.GkrTransfer.Pow.WordHistory
