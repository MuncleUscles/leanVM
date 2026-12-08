import NativeGkrRootQueries
import NativeQueryBudget
import LeanVM.Protocol.Rpm.Cost
import LeanVM.Protocol.ExperimentBridge

namespace AnnexC.GkrTransfer.Pow.RootVerifier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Rpm
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.BusFloor
open AnnexC.GkrTransfer.Pow.RootBoundary AnnexC.GkrTransfer.Pow.RootQueries
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

private abbrev unitCost : KeccakState → Nat := fun _ => 1
def forwardCall (x : KeccakState) : OracleComp Forward KeccakState := liftM (Forward.query x)

def expand : QueryImpl KeccakCalls (OracleComp Forward)
  | .inl bs => keccak256With forwardCall bs
  | .inr x => forwardCall x

private theorem abs_cost : ∀ n st data,
    Common.QueryCostAtMost (absorbWith forwardCall n st data) unitCost (n+1) := by
  intro n
  induction n with
  | zero =>
    intro st data
    exact Common.isWeightBound_query unitCost _
  | succ n ih =>
    intro st data
    have one : Common.QueryCostAtMost (absorbBlockWith forwardCall st (data.take rate)) unitCost 1 :=
      Common.isWeightBound_query unitCost _
    exact (one.bind fun u => ih u (data.drop rate)).mono (by omega)

private theorem step (t : KeccakCalls.Domain) : Common.QueryCostAtMost (expand t) unitCost (hashBlocks t) := by
  rcases t with bs | x
  · have one := abs_cost (bs.length/rate) (Vector.replicate 25 0) bs
    exact (one.bind (fun u => Common.isWeightBound_pure (digestOf u) unitCost 0)).mono (by simp [hashBlocks,rate])
  · exact Common.isWeightBound_query unitCost x

private theorem unit_total {α : Type} (A : OracleComp Forward α) (N : Nat)
    (bound : Common.QueryCostAtMost A unitCost N) : IsTotalQueryBound A N := by
  induction A using OracleComp.inductionOn generalizing N with
  | pure a => trivial
  | query_bind x k ih =>
    rw [Common.isWeightBound_query_bind_iff] at bound
    rw [isTotalQueryBound_query_bind_iff]
    exact ⟨bound.1,fun u => ih u _ (bound.2 u)⟩

abbrev calls := 13102 * 2^30
private abbrev slots := 2^46
private abbrev headerMax := 2^30 + 4

def raw (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) : OracleComp Forward Bool :=
  simulateQ expand (verifierWithHash callKeccak256 callKeccakF1600 prog input proof)

/-- Includes every branch of the pinned verifier, even rejection. Every byte
hash is expanded into its full forward calls on 136-byte blocks and padding. -/
theorem verifier_budget (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    IsTotalQueryBound (raw prog input proof) calls := by
  have count := NativeQueryBudget.queryBound (bytecodeWords prog) (publicInputDigest input) proof
  rw [←Rpm.verifier_eq] at count
  have weighted := isWeightBound_of_isTotalQueryBound hashBlocks (2^30) count
    ((allQ_verifier prog input proof).mono fun _ h => hashBlocks_le_of_short h)
  exact unit_total _ _ (Common.isWeightBound_simulateQ expand hashBlocks unitCost step weighted)

theorem native_run (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    simulateQ (spec:=Forward) perm (raw prog input proof) = leanVmVerifier perm prog input proof := by
  let impl : QueryImpl KeccakCalls M := fun t => match t with
    | .inl bs => keccak256With perm bs
    | .inr x => perm x
  have comp : ∀ t, simulateQ (spec:=Forward) perm (expand t) = impl t := by
    rintro (bs|x)
    · change simulateQ perm (keccak256With forwardCall bs) = _
      rw [Common.simulateQ_keccak256With]
      have h : (fun x => simulateQ (spec:=Forward) perm (forwardCall x)) = perm := by funext x; simp [forwardCall]
      rw [h]
    · simp [expand,impl,forwardCall]
  unfold raw
  rw [QueryImpl.simulateQ_simulateQ_eq_of_apply comp,LeanVM.simulateQ_verifierWithHash,verifier_eq_withHash]
  rfl

theorem header_length (prog : LeanIsaProgram) (input : Digest256) (a b : Four)
    (p : KeccakState × Edges) (seen : p ∈ support ((WordHistory.drawHeader prog input a b).run [])) :
    p.2.length ≤ headerMax := by
  simp only [WordHistory.drawHeader,StateT.run_bind,mem_support_bind_iff] at seen
  obtain ⟨iv,seen1,seen2⟩ := seen
  have upper := (seeded_log iv.2 iv.1 input a b p seen2).1
  have init : iv.2.length ≤ 2^30+1 := by
    have cap := whole_blocks prog
    rw [iv_exact,StateT.run_map] at seen1
    obtain ⟨q,hq,rfl⟩ := OracleComp.mem_support_map_peel _ _ seen1
    refine (walk_length _ _ _ q hq).trans ?_
    rw [subsequent_length]; simp only [List.length_nil,Nat.zero_add]; omega
  unfold headerMax; omega

private theorem numeric {n : Nat} (hn : n ≤ headerMax) :
    (calls:ℝ≥0∞)*(correction KeccakState slots * charge n) ≤ (2:ℝ≥0∞)⁻¹^180 := by
  have corr : correction KeccakState slots ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [slots])) (by finiteness)).mp
    norm_num [slots,ENNReal.toReal_div,ENNReal.toReal_natCast]
  have scale : charge n ≤ charge headerMax := by
    unfold charge
    gcongr
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul' corr scale) zero_le)
  apply (ENNReal.toReal_le_toReal (by unfold charge; finiteness) (by finiteness)).mp
  unfold charge
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [calls,headerMax,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv]

/-- At every reachable size header the number of old entries is bounded.
Starting with that cache, the subsequent run of the actual byte verifier may
use a proof and root chosen from everything the header revealed. -/
theorem verifier_word (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) (old : Edges)
    (root : Digest256) (ht w : Nat) (len : old.length ≤ headerMax) :
    mean ((leanVmVerifier perm prog input proof).run old) (fun p => Rom.ind (
      Rom.extract (RootWord.hashAt old) root ht w ≠ Rom.extract (RootWord.hashAt p.2) root ht w)) ≤ (2:ℝ≥0∞)⁻¹^180 := by
  rw [←native_run]
  exact (changed_word (raw prog input proof) old root ht w calls slots (verifier_budget ..)
    (by unfold slots calls headerMax at *; omega) (by rw [state_count]; norm_num [slots])).trans (numeric len)

end AnnexC.GkrTransfer.Pow.RootVerifier
