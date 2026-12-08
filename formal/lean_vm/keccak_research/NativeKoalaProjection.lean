import SubmittedKoalaPacking
import LeanVM.Protocol.Keccak.Rmfe
import ChallengeEncoding
import Mathlib.Algebra.CharP.Algebra

namespace AnnexC.PinnedKoalaProjection
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.Verifier
open LeanVM.Parameters Polynomial Wave3.PCS
open B_8ea73dbb76bf6d5bafd7c657bcb1c1d3d2566111fae1632f8c6f058d06ccf50e
open B_96d9408c511941fde6b3bff7a3e34611928f5c3e8ccddb6be2f33839d3a29442.AnnexC.KoalaPacking
open scoped BigOperators

/-- Both tables are the exact inputs of the pinned verifier. -/
theorem tables :
    (LeanVmRmfe.embedTable.toList, LeanVmRmfe.projectTable.toList) =
      (rmfeEmbed, rmfeProject) := by decide +kernel

/-- Lift the actual native binary projection of the product of two encoded words. -/
noncomputable def nativeBit (d : Fin 16) (u v : BitVec 16) : Bool := by
  classical
  exact decide (projE (rmfeProject.getD d.val 0)
    ((∑ i ∈ Finset.range 16, C (bitE (u.getLsbD i)) * embP i) *
     (∑ i ∈ Finset.range 16, C (bitE (v.getLsbD i)) * embP i)) = 1)

theorem agrees (d : Fin 16) (u v : BitVec 16) :
    nativeBit d u v = LeanVmRmfe.parity (LeanVmRmfe.mulSteps (LeanVmRmfe.embedBits u 16)
      (LeanVmRmfe.embedBits v 16) 24 &&& LeanVmRmfe.mask d) 47 := by
  classical
  rw [LeanVmRmfe.result.2.2.1]
  unfold nativeBit
  rw [projE_bilin d.isLt]
  cases u.getLsbD d.val <;> cases v.getLsbD d.val <;> simp [bitE]

local instance : Fact (Irreducible koalabearQuinticPoly) := ⟨quintic_irreducible⟩
local instance : CharP AnnexC.Challenge.Target 2130706433 :=
  charP_of_injective_ringHom (AdjoinRoot.of koalabearQuinticPoly).injective 2130706433

/-- Classify the maps into the concrete certified KoalaBear quintic, using the
projection computed by leanVM's imported Annex C polynomial definitions. -/
theorem channels (d : Fin 16) :
    (∃ L : (Fin 47 → AnnexC.Challenge.Target) →ₗ[AnnexC.Challenge.Target] AnnexC.Challenge.Target,
      ∀ u v : BitVec 16, L (wireProduct AnnexC.Challenge.Target u v) =
        if nativeBit d u v then 1 else 0) ↔ d = 0 ∨ d = 15 := by
  simpa only [agrees] using wire_classification AnnexC.Challenge.Target d

end AnnexC.PinnedKoalaProjection
