import NativeGkrTransfer

namespace AnnexC.GkrTransfer
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem pinned_cost : 2 + gkrCost 30 0 = 3242 := by decide

private abbrev limit := 2^128+3242
private noncomputable abbrev δ : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ 512

private theorem limit_room : limit < population KeccakState := by rw [state_count]; decide

private theorem correction_limit : correction KeccakState limit ≤ 1 + δ := by
  have pos : 0 < (2^1600-limit : Nat) := by decide
  rw [correction,state_count]
  apply (ENNReal.toReal_le_toReal
    (ENNReal.div_ne_top (by finiteness) (Nat.cast_ne_zero.mpr pos.ne')) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [limit,δ,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_div]

private theorem phase_fee : 3242 * (δ + repeatCharge limit) ≤ (2:ℝ≥0∞)⁻¹ ^ 436 := by
  unfold repeatCharge
  calc
    _ ≤ 3242 * (δ + (1+δ) * (((limit+1:Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹^576)) := by
      gcongr
      exact correction_limit
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num [δ,limit,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow]

theorem cost_depth {depth : Nat} (h : depth ≤ 30) : 2+gkrCost depth 0 ≤ 3242 := by
  have all : ∀ i < 31, 2+gkrCost i 0 ≤ 3242 := by decide
  exact all depth (by omega)

/-- Every grand-product layer and child-product guard in the actual bus verifier.
From a clean entry capacity, moving from independent challenges to the compiled
lazy permutation increases any success payoff by at most 2^-436. -/
theorem deployed_grand_products (prog : LeanIsaProgram) (sizes : Sizes) (ha : sizes.Admissible prog)
    (s : VerifierProgramState) (log : Edges) (gr : s.sponge.ground = none)
    (clean : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (pay : E × List E × List E → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1) :
    let l := verifierLayout prog sizes
    let depth := (busLayout [0,l.logMemory,l.logBytecode] l.push).depth
    real pay (verifyGkrGrandProducts depth) s log ≤ ideal pay (verifyGkrGrandProducts depth) s.stream +
      (2:ℝ≥0∞)⁻¹ ^ 436 := by
  dsimp only
  let l := verifierLayout prog sizes
  let D := (busLayout [0,l.logMemory,l.logBytecode] l.push).depth
  have depth : D ≤ 30 := by
    dsimp only [D,l]
    rw [busLayout_depth_verifier]
    exact busDepth_le ha
  have cost := cost_depth depth
  have le := grand_products D limit δ pay unit s log gr clean (Nat.add_le_add length cost)
    limit_room correction_limit
  apply le.trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right
    (show ((2+gkrCost D 0:Nat):ℝ≥0∞) ≤ 3242 by exact_mod_cast cost) zero_le).trans phase_fee)

end AnnexC.GkrTransfer
