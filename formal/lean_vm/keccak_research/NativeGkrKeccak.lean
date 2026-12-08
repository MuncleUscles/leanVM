import NativeGkrPowTransfer
import NativeQueryBudget
import LeanVM.Wire.Honest
import LeanVM.Protocol.EndToEnd.Sound.Moves

namespace AnnexC.GkrTransfer.Pow
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000


theorem allowed {A : Type} (p : VerifierProgram A) (wire : LeanVM.Wire.NoOpenA p)
    (moves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) p) : WithGrind p := by
  induction p with
  | ret | fail => trivial
  | read k ih | sample k ih => exact fun x => ih x (wire x) (moves x)
  | grind b k ih => exact ⟨moves.1, ih wire moves.2.2⟩
  | commit | query => exact wire.elim

attribute [local irreducible] verifyKeccak

theorem keccak_allowed (logSteps : Nat) (inst output : List E) : WithGrind (verifyKeccak logSteps inst output) :=
  allowed (verifyKeccak logSteps inst output) ((LeanVM.Wire.noOpen_iff (verifyKeccak logSteps inst output)).mp (LeanVM.Wire.noOpen_verifyKeccak logSteps inst output))
    (moves_verifyKeccak_le (B:=64) (by decide) logSteps inst output)

private abbrev limit := 2^128+16384
private noncomputable abbrev δ : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ 512

private theorem limit_room : limit < population KeccakState := by rw [state_count]; decide

private theorem correction_limit : correction KeccakState limit ≤ 1 + δ := by
  have pos : 0 < (2^1600-limit : Nat) := by decide
  rw [correction,state_count]
  apply (ENNReal.toReal_le_toReal
    (ENNReal.div_ne_top (by finiteness) (Nat.cast_ne_zero.mpr pos.ne')) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [limit,δ,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_div]

private theorem phase_fee : 16384 * (δ + repeatCharge limit) ≤ (2:ℝ≥0∞)⁻¹ ^ 433 := by
  unfold repeatCharge
  calc
    _ ≤ 16384 * (δ + (1+δ) * (((limit+1:Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹^576)) := by
      gcongr
      exact correction_limit
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num [δ,limit,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow]


theorem phase {A : Type} (p : VerifierProgram A) (only : WithGrind p) (n : Nat)
    (cost : VerifierProgram.CostLE 0 p n) (cap : n ≤ 16384)
    (s : VerifierProgramState) (log : Edges) (clean : ¬sharedCap log s.sponge.state)
    (length : log.length ≤ 2^128) (pay : A → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1) :
    real pay p s log ≤ idealPow pay p s.stream s.sponge.ground + (2:ℝ≥0∞)⁻¹ ^ 433 := by
  have bound := compare pay unit limit δ limit_room correction_limit p only n cost s log clean (Nat.add_le_add length cap)
  apply bound.trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (show (↑n:ℝ≥0∞) ≤ 16384 by exact_mod_cast cap) zero_le).trans phase_fee)

/-- The actual pinned verifyKeccak, including its 12 layer verifiers for two
segments, packing and both openings, evaluated on the supplied proof scalars.
The bound compares one compiled run to the same verifier with fresh independent
challenges and the native grinding discount. The incoming log must have a fresh
capacity. Oracle calls by a prover selecting a proof are outside this phase. -/
theorem verify_keccak (logSteps : Nat) (inst output : List E) (dim : inst.length ≤ 30)
    (s : VerifierProgramState) (log : Edges) (clean : ¬sharedCap log s.sponge.state)
    (length : log.length ≤ 2^128)
    (pay : List ColumnClaim × List E × List E → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1) :
    real pay (verifyKeccak logSteps inst output) s log ≤
      idealPow pay (verifyKeccak logSteps inst output) s.stream s.sponge.ground + (2:ℝ≥0∞)⁻¹ ^ 433 := by
  exact phase _ (keccak_allowed logSteps inst output) _ (NativeQueryBudget.verifyReduction (height:=0) logSteps inst output dim)
    (by decide) s log clean length pay unit

end AnnexC.GkrTransfer.Pow
