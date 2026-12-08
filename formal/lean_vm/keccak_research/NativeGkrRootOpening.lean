import NativeGkrRootSeparation

namespace AnnexC.GkrTransfer.Pow.RootOpening
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private abbrev headMax := 2^30+4
private abbrev edgesMax := RootVerifier.calls+headMax

private theorem numeric :
    (RootVerifier.calls:ℝ≥0∞)*(correction KeccakState edgesMax * RootSeparation.charge edgesMax) ≤ (2:ℝ≥0∞)⁻¹^167 := by
  have corr : correction KeccakState edgesMax ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [edgesMax,headMax,RootVerifier.calls])) (by finiteness)).mp
    norm_num [edgesMax,headMax,RootVerifier.calls,ENNReal.toReal_div,ENNReal.toReal_natCast]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le)
  unfold RootSeparation.charge
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [edgesMax,headMax,RootVerifier.calls,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv]

theorem verifier_separated (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) (old : Edges)
    (ok : RootSeparation.Safe old) (size : old.length ≤ headMax) :
    mean ((leanVmVerifier perm prog input proof).run old) (fun z => Rom.ind (¬ RootSeparation.Safe z.2)) ≤ (2:ℝ≥0∞)⁻¹^167 := by
  rw [←RootVerifier.native_run]
  exact (RootSeparation.chance _ _ edgesMax (RootVerifier.verifier_budget ..) old ok
    (by unfold edgesMax; omega) (by rw [state_count]; norm_num [edgesMax,headMax,RootVerifier.calls])).trans numeric

/-- Some authentication path in the final cache opens a row different from
the one extracted for its position when this root was chosen. -/
noncomputable def disagrees (old final : Edges) (root : Digest256) (ht w : Nat) : Prop :=
  ∃ (pos : Nat) (o : Opening), openOneWithHash (m:=Option) (RootWord.hashAt final) root ht w pos o = some true ∧
    Rom.extract (RootWord.hashAt old) root ht w (pos % 2^ht) ≠ o.leaf

theorem verifier_openings (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) (old : Edges)
    (root : Digest256) (ht w : Nat) (ok : RootSeparation.Safe old) (size : old.length ≤ headMax) :
    mean ((leanVmVerifier perm prog input proof).run old) (fun z => Rom.ind (disagrees old z.2 root ht w)) ≤
      (2:ℝ≥0∞)⁻¹^167 + (2:ℝ≥0∞)⁻¹^180 := by
  let change (z : Bool × Edges) := Rom.extract (RootWord.hashAt old) root ht w ≠ Rom.extract (RootWord.hashAt z.2) root ht w
  have cover (z : Bool × Edges) : Rom.ind (disagrees old z.2 root ht w) ≤ Rom.ind (¬RootSeparation.Safe z.2) + Rom.ind (change z) := by
    by_cases good : RootSeparation.Safe z.2
    · by_cases eq : change z
      · rw [Rom.ind_of eq]; exact (Rom.ind_le_one _).trans le_add_self
      · have stable : Rom.extract (RootWord.hashAt old) root ht w = Rom.extract (RootWord.hashAt z.2) root ht w := not_ne_iff.mp eq
        have no : ¬disagrees old z.2 root ht w := by
          rintro ⟨pos,o,opened,ne⟩
          exact ne (RootLeaf.bound_leaf _ _ root ht w pos o (RootSeparation.separated good) stable opened)
        rw [Rom.ind_of_not no]; exact zero_le
    · rw [Rom.ind_of good]; exact (Rom.ind_le_one _).trans le_self_add
  apply (mean_le _ (fun z _ => cover z)).trans
  unfold mean
  simp only [mul_add,tsum_add]
  exact add_le_add (verifier_separated prog input proof old ok size) (RootVerifier.verifier_word prog input proof old root ht w size)

end AnnexC.GkrTransfer.Pow.RootOpening
