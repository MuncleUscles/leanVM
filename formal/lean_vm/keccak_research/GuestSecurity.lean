module

public import VerifierSubstitution
public import Statement.Corollaries
public import LeanVM.Protocol.KnowledgeSoundness

/-! The signed Annex C verifier in the pinned random-permutation experiment, with
leanVM's concrete extractor and the aggregation guest's actual signature claims. -/

@[expose] public section
namespace AnnexC.GuestSecurity

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Node LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

/-- This invokes the pinned proof for its concrete extractor. -/
theorem signed_knowledge (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[BreaksKnowledgeSoundness transcriptExtractor z] ≤
      knowledgeSoundnessBound Q :=
  (Substitution.knowledge_iff transcriptExtractor).2 knowledgeSoundness_holds A Q budget

/-- The real guest's public statement, signature checks and multiset coverage,
or one of the pinned digest-binding collision candidates. -/
def explainsSignatures (s : NodeStatement) (d : Decoding) : Prop :=
  (d.iv = deployedIv Guest.guestProgram ∧ d.statement = s ∧ SignatureClaimsHeld s d.witness) ∨
    ∃ p ∈ collisionCandidates d.iv d.statement (deployedIv Guest.guestProgram) s, Collides p.1 p.2

/-- Transfer the pinned aggregate statement for the same decoder and extractor.
All directly supplied raw signatures verify. The guest can also cover declared
claims with child statements under the upstream multiset counting rule. -/
theorem signature_claims_bound (decoder : CostMachine.Program) (extractor : StraightLineExtractor)
    (native : AggregateSound decoder extractor) (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[∃ s : NodeStatement,
      z.accepted ∧ z.program = Guest.guestProgram ∧
      publicInputDigest z.input = statementDigest (deployedIv Guest.guestProgram) s ∧
      s.deferredClaim.Holds (bytecodeWords Guest.guestProgram) ∧
      ¬ ∃ t : Execution z.program, ∃ d : Decoding,
        extractor z.program z.input z.transcript z.proof = some t ∧
        CostMachine.output decoder (guestWitnessDecoderBudget t)
          (CostMachine.encodeGuestWitnessDecoderInput z.program t) = some (CostMachine.encode d) ∧
        explainsSignatures s d] ≤ knowledgeSoundnessBound Q := by
  rw [Substitution.experiment_eq]
  refine (prEvent_mono _ _ _ ?_).trans (native A Q budget)
  rintro z ⟨s, ha, hp, hi, hc, he⟩
  refine ⟨s, ha, hp, hi, hc, ?_⟩
  rintro ⟨t, d, ht, hd, hx⟩
  apply he
  refine ⟨t, d, ht, hd, ?_⟩
  rcases hx with ⟨hiv, hs, hnode⟩ | hcollision
  · exact Or.inl ⟨hiv, hs, hnode.1⟩
  · exact Or.inr hcollision

/-- The first term of the pinned error estimate alone is at least 2⁻¹¹¹.
The inequality concerns the published upper bound on the error probability. -/
theorem estimate_floor (Q : Nat) :
    (2 : ℝ≥0∞)⁻¹ ^ 111 ≤ knowledgeSoundnessBound Q := by
  unfold knowledgeSoundnessBound
  have n : (2^14 : ℝ≥0∞) ≤ (Q : ℝ≥0∞) + 2^14 := le_add_of_nonneg_left zero_le
  calc
    (2 : ℝ≥0∞)⁻¹ ^ 111 = (2^14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 := by
      rw [show 125 = 14 + 111 by decide, pow_add, ← mul_assoc, ← mul_pow,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
    _ ≤ _ := (mul_le_mul_left n _).trans (le_add_of_nonneg_right zero_le)

end AnnexC.GuestSecurity
