module

public import SignedVerifier
public import Statement.LeanVm

/-! Substitute the signed Annex C arithmetic in the pinned execution verifier.
Both sides use the original table phase, sponge, ring switching, PCS and proof
consumption check. The random-permutation experiment records the same adversary
queries and outcome. -/

@[expose] public section
namespace AnnexC.Substitution

open AnnexC.SignedArithmetic
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open scoped ENNReal

private theorem layer_height (h step : Nat) (c : KeccakClaim) :
    verifyKeccakLayer (h-4+4) step c = verifyKeccakLayer h step c := by
  simp only [verifyKeccakLayer,Nat.add_sub_cancel]

private theorem layers_height (h : Nat) (ss : List Nat) (c : KeccakClaim) :
    keccakLayers (h-4+4) ss c = keccakLayers h ss c := by
  induction ss generalizing c with
  | nil => rfl
  | cons s ss ih => simp only [keccakLayers,layer_height,ih]

private theorem open_height (h : Nat) (c : KeccakClaim) (f n : Nat) (v : E) :
    keccakOpen (h-4+4) c f n v = keccakOpen h c f n v := by
  simp only [keccakOpen,keccakSlotWeights,Nat.add_sub_cancel]

private theorem same_height (h : Nat) (pt out : List E) :
    verifyKeccak (h-4+4) pt out = verifyKeccak h pt out := by
  simp only [verifyKeccak,layers_height,open_height,Nat.add_sub_cancel]

noncomputable def phase (layout : Layout) (evaluations : List (List E × List E)) :
    VerifierProgram VerifierBound.Result :=
  let (pt,values) := evaluations.getD opKeccak ([],[])
  let output := (List.range 25).map fun lane => values.getD (keccakOut+lane) 0
  let h := layout.tableLogHeights.getD opKeccak 0
  SignedVerifier.checkedVerifier (h-4) pt (words output)

theorem phase_eq (layout : Layout) (evaluations : List (List E × List E)) :
    phase layout evaluations = keccakPhase layout evaluations := by
  have ok (xs : List E) : ∀ w ∈ words xs, PackedEvaluation.canonical w := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact SignedVerifier.encoding_ok x
  simp only [phase,keccakPhase,SignedVerifier.checkedVerifier,ite_eq_left (ok _),
    SignedVerifier.verifier_eq,same_height]

/-- The upstream seven phases in `verifyExecution`, using the actual table
evaluations and passing the returned claims to the native PCS. -/
noncomputable def execution (bytecodeValue : List K → List E → E → VerifierProgram Unit)
    (bytecode : List K) (publicInput : Digest256) : VerifierProgram Unit := do
  let (layout,rate) ← readAnnouncedSizes bytecode
  commitStack layout.stackLog rate
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance bytecodeValue layout
  let evaluations ← tablePhase layout bus
  let publicClaims ← publicInputPhase layout publicInput
  let (outputs,point,slices) ← phase layout evaluations
  let claims := (bus.claims ++ tableColumnClaims evaluations) ++ publicClaims ++ outputs
  let (target,weight) ← ringSwitch point slices
  verifyStackedOpening layout.stackLog rate
    (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])

theorem execution_eq (bytecodeValue : List K → List E → E → VerifierProgram Unit)
    (bytecode : List K) (publicInput : Digest256) :
    execution bytecodeValue bytecode publicInput = verifyExecution bytecodeValue bytecode publicInput := by
  simp only [execution,verifyExecution,phase_eq]

noncomputable def fullVerifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) : m Bool := do
  let bytecode := bytecodeWords program
  let pub := publicInputDigest input
  let seed ← spongeSeedWith π bytecode pub
  runProof π (do execution computedBytecodeValue bytecode pub; return true) seed proof

/-- Includes absorption, grinding, challenge generation, open verification and
the end-of-stream check, for every monad, permutation implementation and proof. -/
theorem fullVerifier_eq {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    fullVerifier π program input proof = leanVmVerifier π program input proof := by
  simp only [fullVerifier,leanVmVerifier,verifyWith,leanVmVerifierProgram,execution_eq]

noncomputable def deferredVerifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (bytecode : List K) (iv pub : Digest256) (claim : BytecodeClaim) (proof : Proof) : m Bool := do
  let seed ← π (seedInput iv pub)
  runProof π (do execution (claimedBytecodeValue claim) bytecode pub; return true) seed proof

theorem deferred_eq {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (bytecode : List K) (iv pub : Digest256) (claim : BytecodeClaim) (proof : Proof) :
    deferredVerifier π bytecode iv pub claim proof = verifyDeferredWith π bytecode iv pub claim proof := by
  simp only [deferredVerifier,verifyDeferredWith,deferringVerifierProgram,execution_eq]

noncomputable def experiment (A : RandomPermutationAdversary) : ProbComp ExperimentOutcome :=
  Common.runWithRandomPermutation do
    let (((p,i),proof),log) ← (simulateQ Common.loggedOracles A).run []
    let accepted ← fullVerifier Common.queryPermutation p i proof
    return ⟨p,i,proof,accepted,log⟩

theorem experiment_eq (A : RandomPermutationAdversary) : experiment A = knowledgeSoundnessExperiment A := by
  simp only [experiment,knowledgeSoundnessExperiment,fullVerifier_eq]

/-- Transfers the pinned verifier's own query-dependent knowledge-soundness
statement to the signed arithmetic for the same extractor and event. -/
theorem knowledge_iff (extractor : StraightLineExtractor) :
    (∀ (A : RandomPermutationAdversary) (Q : Nat),
      Common.QueryCostAtMost A Common.permutationCallCost Q →
      Pr{let z ← experiment A}[BreaksKnowledgeSoundness extractor z] ≤ knowledgeSoundnessBound Q) ↔
      KnowledgeSoundness extractor := by
  simp only [experiment_eq,KnowledgeSoundness]

end AnnexC.Substitution
