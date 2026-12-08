import NativeOodHeader

namespace AnnexC.OodEntry
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.FreshOod OracleComp OracleSpec

/-- Cut the actual verifier immediately after sampling the OOD point. The suffix
reads its claimed value, then executes the original front, ring, and WHIR phases. -/
theorem prefix_in_verifyExecution (ev : List K → List E → E → VerifierProgram Unit)
    (code : List K) (input : Digest256) :
    ∃ tail : Layout × Nat → List E → VerifierProgram Unit,
      verifyExecution ev code input =
        (readAnnouncedSizes code).bind fun lr =>
          (commitStack lr.1.stackLog lr.2).bind fun _ =>
            (prefixProgram lr.1.stackLog).bind (tail lr) := by
  let tail : Layout × Nat → List E → VerifierProgram Unit := fun lr z => do
    let y ← VerifierProgram.readScalar
    let (claims,pt,slices) ← frontProg ev lr.1 input
    let (value,weight) ← ringSwitch pt slices
    verifyStackedOpening lr.1.stackLog lr.2
      (ringSwitchClaim lr.1 value weight :: claims.map (·.stackClaim lr.1) ++ [oodClaim z y])
  refine ⟨tail,?_⟩
  rw [verifyExecution_claims,verifyExecutionClaims_eq]
  simp only [VerifierProgram.bind_eq]
  apply congrArg
  funext lr
  obtain ⟨layout,rate⟩ := lr
  simp only [veBody,tail,prefix_in_readOod,VerifierProgram.bind_eq,VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

private theorem seeded_entry_of (log : Edges) (iv d : Digest256) (a b : Four)
    (p : KeccakState × Edges) (seen : p ∈ support ((seededHeader iv d a b).run log))
    (lo hi nonce : E) (n H : Nat) (room : log.length+3+n ≤ H)
    (fresh : Common.forwardLookup log (nonceInput p.1 lo hi nonce) = none) :
    entryException (rootSponge p.1 lo hi) nonce n H p.2 = 0 := by
  obtain ⟨size,lookup⟩ := seeded_log log iv d a b p seen
  exact entry_zero (rootSponge p.1 lo hi) nonce n H p.2 (by change 2 ≠ 4; decide)
    ((lookup _ (nonce_tag p.1 lo hi nonce)).trans fresh) (by omega)

/-- With no prior queries, the entry exception is identically zero for every
header output, every root, and every fixed nonce. The budget counts up to
three forward calls before the remaining OOD coordinates. -/
theorem seeded_empty_entry (iv d : Digest256) (a b : Four) (p : KeccakState × Edges)
    (log : Edges) (empty : log = []) (seen : p ∈ support ((seededHeader iv d a b).run log))
    (lo hi nonce : E) (n H : Nat) (room : 3+n ≤ H) :
    entryException (rootSponge p.1 lo hi) nonce n H p.2 = 0 := by
  apply seeded_entry_of log iv d a b p seen lo hi nonce n H
  · simpa only [empty,List.length_nil,Nat.zero_add] using room
  · rw [empty]
    rfl

end AnnexC.OodEntry
