import NativePackingWeight
import SubmittedPackSeparation

/-! Binding of Boolean packing separation to the actual verifier sampled at
leanVM d3228718, Statement/Verifier/Keccak.lean:90–95,116–121. -/
namespace AnnexC.NativePackChallengeBinding

open B_a52af8f2b83896b56cc2f6598a687dd302b5e2ee09f953d8f7a39ad43c5adb68.AnnexC
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open scoped BigOperators
local instance : Algebra (ZMod 2) E := ZMod.algebra E 2

noncomputable def value (s : E) (w : Fin 16 → ZMod 2) : E :=
  ∑ i : Fin 16, algebraMap (ZMod 2) E (w i) * (keccakInstanceWeights s).getD i.val 0

theorem binding (s : E) : PackChallenge.packedValue s = value s := by
  funext w
  simp only [PackChallenge.packedValue, value, NativePackingWeight.transcription]

noncomputable def normalized (s : E) (w : Fin 16 → ZMod 2) : E :=
  value s w / sumE (keccakInstanceWeights s)

theorem normalized_binding (s : E) : PackChallenge.normalizedValue s = normalized s := by
  funext w
  simp only [PackChallenge.normalizedValue, normalized, binding, NativePackingWeight.transcription]
  rfl

open scoped Classical in
theorem native :
    (∀ s : E, s^(2^16 : Nat) ≠ s → Function.Injective (value s) ∧ Function.Injective (normalized s)) ∧
    (PackChallenge.challenges (fun s : E => ¬(Function.Injective (value s) ∧
      Function.Injective (normalized s)))).card ≤ 2^16 := by
  simpa only [binding, normalized_binding] using PackChallenge.verifier_pack_separation (F := E) card_E

end AnnexC.NativePackChallengeBinding
