import NativeGkrPostCommit
import NativeIvSeed225

namespace AnnexC.GkrTransfer.Pow.Seeded
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- All verifier operations from bytecode hashing through the two terminal
Keccak openings run against the same random permutation, starting with the
actual proof stream and root. -/
noncomputable def runToKeccak (code : List K) (input : Digest256) (tape : List E)
    (os : List (List Opening)) : M (Option (Observations × VerifierProgramState)) := do
  let seed ← spongeSeedWith perm code input
  Compile.run perm ((readAnnouncedSizes code).bind fun lr =>
    (commitStack lr.1.stackLog lr.2).bind fun _ => PostCommit.throughKeccak lr.1 input)
    ⟨⟨seed,[],none⟩,tape,os,[]⟩

private def entered (v : KeccakState) (lo hi : E) (rest : List E) (os : List (List Opening))
    (shape : Nat × Nat) : VerifierProgramState :=
  ⟨rootSponge v lo hi,rest,os,[(digestFromHalves (lo,hi),shape)]⟩

theorem run_exact (code : List K) (d : Digest256) (a b : Four) (lo hi : E) (rest : List E)
    (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf code (a.words ++ b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape) :
    runToKeccak code d (a.words ++ b.words ++ lo::hi::rest) os =
      (do let iv ← fiatShamirIvWith perm code
          let v ← seededHeader iv d a b
          Compile.run perm (PostCommit.throughKeccak lr.1 d) (entered v lo hi rest os shape)) := by
  simp only [runToKeccak,spongeSeedWith,seededHeader,headerDraws,bind_assoc]
  congr 1; funext iv
  congr 1; funext seed
  exact run_header perm code a b lr shape sizes valid seed lo hi rest os _

private noncomputable abbrev err := (2:ℝ≥0∞)⁻¹ ^ 153
private abbrev limit := 2^128

private theorem offset {A : Type} (x : ProbComp A) (f : A → ℝ≥0∞) (b : ℝ≥0∞) :
    mean x (fun p => b+f p) = b + mean x f := by
  unfold mean
  simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]

private theorem header (iv d : Digest256) (a b : Four) (log : Edges) (len : log.length+3 ≤ limit)
    (fresh : Common.forwardLookup log (seedInput iv d) = none) (f : KeccakState × Edges → ℝ≥0∞)
    (unit : ∀ p, f p ≤ 1) (bound : ∀ p, ¬sharedCap p.2 p.1 → p.2.length ≤ limit → f p ≤ err) :
    mean ((seededHeader iv d a b).run log) f ≤ err + 3 * repeatCharge limit := by
  let W := (seededHeader iv d a b).run log
  let hit := fun (p : KeccakState × Edges) => Rom.ind (sharedCap p.2 p.1)
  have cut : mean W f ≤ mean W (fun p => err + hit p) := by
    apply mean_le
    intro p seen
    by_cases h : sharedCap p.2 p.1
    · simpa only [hit,Rom.ind_of h] using (unit p).trans (show (1:ℝ≥0∞) ≤ err+1 from le_add_self)
    · rw [show hit p = 0 from Rom.ind_of_not h,add_zero]
      exact bound p h ((seeded_log log iv d a b p seen).1.trans len)
  apply (cut.trans_eq (offset W hit err)).trans
  apply add_le_add le_rfl
  change mean ((seededHeader iv d a b).run log) _ ≤ _
  rw [HeaderRisk.header_walk]
  apply HeaderRisk.bounded_walk
  · intro f hf u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl <;> exact Rom.capOf_duplexInput _
  · exact fresh
  · change log.length+2 ≤ limit
    omega
  · rw [state_count]; decide

private theorem numeric : err + 3 * repeatCharge limit + (2:ℝ≥0∞)⁻¹^225 ≤ (2:ℝ≥0∞)⁻¹ ^ 152 := by
  have corr : correction KeccakState limit ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [limit])) (by finiteness)).mp
    norm_num [limit,ENNReal.toReal_div,ENNReal.toReal_natCast]
  unfold repeatCharge
  apply le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le)) le_rfl)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  unfold err limit
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast]

/-- Lift a bound at a fresh post-commitment state to the actual compiled prefix
for every fixed typed bytecode. The bytecode-IV, seed, sizes and commitment
are included; the initial log is empty. The proof tape is fixed before hashing. -/
theorem from_program (prog : LeanIsaProgram) (d : Digest256) (a b : Four) (lo hi : E)
    (rest : List E) (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape) (ev : Observations → Prop)
    (bound : ∀ (v : KeccakState) (log : Edges), ¬sharedCap log v → log.length ≤ limit →
      real (fun z _ => indE (ev z)) (PostCommit.throughKeccak lr.1 d) (entered v lo hi rest os shape) log ≤ err) :
    mean ((runToKeccak (bytecodeWords prog) d (a.words++b.words++lo::hi::rest) os).run [])
      (paid (fun z _ => indE (ev z))) ≤ (2:ℝ≥0∞)⁻¹ ^ 152 := by
  let code := bytecodeWords prog
  let W := (fiatShamirIvWith perm code).run []
  let F := fun (p : KeccakState × Edges) => real (fun z _ => indE (ev z))
    (PostCommit.throughKeccak lr.1 d) (entered p.1 lo hi rest os shape) p.2
  have unit : ∀ p, F p ≤ 1 := fun _ => mean_cap _ _ 1 (paid_cap _ fun _ _ => indE_le_one _)
  let hit := fun (p : Digest256 × Edges) => Rom.ind (Common.forwardLookup p.2 (seedInput p.1 d) ≠ none)
  rw [run_exact _ _ _ _ _ _ _ _ _ _ sizes valid,StateT.run_bind,mean_seq]
  change mean W _ ≤ _
  apply le_trans (mean_le W (g:=fun p => err + 3 * repeatCharge limit + hit p) ?_) ?_
  · intro p seen
    rw [StateT.run_bind,mean_seq]
    change mean ((seededHeader p.1 d a b).run p.2) F ≤ _
    by_cases fresh : Common.forwardLookup p.2 (seedInput p.1 d) = none
    · have hlen : p.2.length ≤ 0+(ivData code).length / KeccakHash.rate+1 := by
        change p ∈ support ((fiatShamirIvWith perm code).run []) at seen
        rw [iv_exact,StateT.run_map] at seen
        obtain ⟨q,hq,rfl⟩ := OracleComp.mem_support_map_peel _ _ seen
        exact (walk_length _ _ _ q hq).trans (by rw [subsequent_length]; simp)
      have cap := whole_blocks prog
      change (ivData code).length / KeccakHash.rate ≤ 2^30 at cap
      exact (header _ _ _ _ _ (by unfold limit; omega) fresh F unit (fun z => bound z.1 z.2)).trans le_self_add
    · rw [show hit p = 1 from Rom.ind_of fresh]
      exact (mean_cap _ F 1 unit).trans le_add_self
  · rw [offset W hit]
    exact (add_le_add le_rfl (IvDistribution.native_seed225 prog d)).trans numeric

theorem padded_digest (P : Nat) (admitted : P+4 ≤ 23) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (prog : LeanIsaProgram) (input : Digest256)
    (a b : Four) (lo hi : E) (rest : List E) (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape)
    (hl : LayoutBounds lr.1) (hh : lr.1.tableLogHeights[opKeccak]? = some (P+4))
    (low : lr.1.stackLog ≠ 0) (height : lr.1.stackLog ≤ Whir.maxLogStack) (S : Strategy) (h : List Ev) :
    mean ((runToKeccak (bytecodeWords prog) input (a.words++b.words++lo::hi::rest) os).run [])
      (paid (fun z _ => indE (openings (P+4) col z.2 ∧ z.1.2 = reported (P+4) out z.1.1))) ≤ (2:ℝ≥0∞)⁻¹ ^ 152 := by
  apply from_program _ _ _ _ _ _ _ _ _ _ sizes valid _
  intro v log fresh length
  exact PostCommit.padded_digest P admitted col out path replay wrong lr.1 input hl hh low height
    (entered v lo hi rest os shape) log rfl fresh length S h

end AnnexC.GkrTransfer.Pow.Seeded
