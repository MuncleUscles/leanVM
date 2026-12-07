import NativePackingWeight
import SubmittedPackSeparation

/-! Binding of Boolean packing separation to the actual verifier sampled at
leanVM d3228718, Statement/Verifier/Keccak.lean:90–95,116–121. -/
namespace AnnexC.NativePackChallengeBinding

open B_ecd94ecfdfbf107d54a5ee0a9886b79f6cf8b43de1c5a39158df5fadbeaabba9.AnnexC
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open scoped BigOperators
local instance : Algebra (ZMod 2) E := ZMod.algebra E 2

noncomputable def value (s : E) (w : Fin 16 → ZMod 2) : E :=
  ∑ i : Fin 16, algebraMap (ZMod 2) E (w i) * (keccakInstanceWeights s).getD i.val 0

theorem binding (s : E) : PackChallenge.packedValue s = value s := by
  funext w
  simp only [PackChallenge.packedValue, value, NativePackingWeight.transcription]

open scoped Classical in
theorem native :
    (∀ s : E, s^(2^16 : Nat) ≠ s → Function.Injective (value s)) ∧
    (PackChallenge.challenges (fun s : E => ¬Function.Injective (value s))).card ≤ 2^16 := by
  simpa only [binding] using PackChallenge.verifier_pack_separation (F := E) card_E

end AnnexC.NativePackChallengeBinding
