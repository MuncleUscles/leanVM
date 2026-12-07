import LeanVM.Protocol.Verifier.Cost
import LeanVM.Protocol.Verifier
import LeanVM.ToMathlib.List

/-! Query budget of the deployed Keccak sumchecks in leanEthereum/leanVM at
d3228718029c792de015f75f469624ba2ac8f080. The verifier's native cost unit is
one quarter of an oracle query. The original upper bound allows the five-quarter
cost of a nonzero grind at every sumcheck. A round with at most eight
coefficients has zero grinding bits in both wire modes.

The proof follows the structure and adapts the cost composition proofs in
formal/lean_vm/LeanVM/Protocol/Verifier/Cost.lean lines 197–223, 579–677,
696–705 and 942–988 (leanVM project, MIT / Apache-2.0). The executable
sumcheck branches are in formal/Statement/Verifier/Bus.lean lines 35–45.
The layer and initial grinds are in formal/Statement/Verifier/Keccak.lean
lines 116, 133 and 195. Positive grinds keep their original price. -/

namespace AnnexC.NativeQueryBudget
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec

variable {height : Nat}

/-- A grind with a numerator no larger than eight is a pure return in the executable verifier. -/
theorem small_grind (n : Nat) (hn : n ≤ 8) :
    VerifierProgram.Costs height (VerifierProgram.grindProofOfWork (grindingBits n)) 0 (fun _ => True) := by
  have table : ∀ i < 9, grindingBits i = 0 := by decide
  rw [table n (by omega)]
  trivial

def shortRoundCost (count : Nat) : Nat := max count 2 - 1 + 4

def layerCost (length : Nat) : Nat :=
  productBits + 5 + 4 + length * shortRoundCost 3 + keccakLocalBits * shortRoundCost 4 + 3 + 4

def reductionCost (length : Nat) : Nat :=
  4 * keccakSegmentBits + 4 * keccakLaneBits + 1 + keccakDepth * layerCost length +
    (qkeccakSlotBits * shortRoundCost 3 + 1) + 4 * shortRoundCost 3 + qkeccakSlotBits * shortRoundCost 3 + kBits

def totalCost : Nat :=
  8 + 2 + oodCost + busCost + tableCost + 4 + reductionCost 27 + ringCost + (4 + whirBound)

theorem roundPolynomial (count : ℕ) (small : count ≤ 8) (claim : E) (eq : Option E) :
    VerifierProgram.Costs height (sumcheckRoundPoly count claim eq) (max count 2 - 1)
      fun _ ↦ True := by
  cases eq with
  | none =>
    refine VerifierProgram.Costs.seq VerifierProgram.Costs.readE (fun _ _ ↦
        VerifierProgram.Costs.seq (VerifierProgram.Costs.readN _)
      (fun _ _ ↦ VerifierProgram.Costs.seq (small_grind _ (by omega))
        (fun _ _ ↦ trivial) ?_) ?_) ?_ <;> omega
  | some r =>
    exact VerifierProgram.Costs.seq (VerifierProgram.Costs.readN _) (fun _ _ ↦
      VerifierProgram.Costs.seq (small_grind _ (by omega)) (fun _ _ ↦ trivial) (by omega))
      (by omega)

/-- A sumcheck of `k` rounds costs `k · shortRoundCost count`, and returns `k` challenges. -/
theorem sumcheckCost (count : ℕ) (small : count ≤ 8) : ∀ (claim : E) (eqs : List (Option E)),
    VerifierProgram.Costs height (sumcheck claim count eqs) (eqs.length * shortRoundCost count)
      fun r ↦ r.1.length = eqs.length
  | _, [] => rfl
  | claim, e :: es => by
    refine VerifierProgram.Costs.seq (roundPolynomial count small claim e) (fun msg _ ↦
      VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun c _ ↦
        VerifierProgram.Costs.seq (sumcheckCost count small _ es) (fun r hr ↦ ?_) ?_) ?_) ?_
    · obtain ⟨point, final⟩ := r
      show (c :: point).length = (e :: es).length
      simpa using hr
    all_goals simp only [List.length_cons, Nat.succ_mul, shortRoundCost]; omega

theorem packRounds : ∀ (point : List E) (value : E),
    VerifierProgram.Costs height (keccakPackRounds point value) (point.length * shortRoundCost 3)
      fun r ↦ r.2.length = point.length
  | [], _ => rfl
  | r :: rs, value => by
    refine VerifierProgram.Costs.seq (roundPolynomial 3 (by decide) _ _) (fun _ _ ↦
        VerifierProgram.Costs.seq
      VerifierProgram.Costs.sampleE (fun c _ ↦ VerifierProgram.Costs.seq (packRounds
          rs _)
        (fun t ht ↦ ?_) ?_) ?_) ?_
    · obtain ⟨v, p⟩ := t
      show (c :: p).length = (r :: rs).length
      simpa using ht
    all_goals simp only [List.length_cons, Nat.succ_mul, shortRoundCost]; omega

/-- One layer of the Keccak reduction keeps the claim's point length. -/
theorem layer (logSteps step : ℕ) (claim : KeccakClaim) :
    VerifierProgram.Costs height (verifyKeccakLayer logSteps step claim)
      (layerCost claim.point.length) fun c ↦ c.point.length = claim.point.length := by
  rw [verifyKeccakLayer_packed]
  have hr4 : shortRoundCost 4 = 7 := rfl
  have hr3 : shortRoundCost 3 = 6 := rfl
  refine VerifierProgram.Costs.seq (VerifierProgram.Costs.readN _) (fun _ _ ↦
      VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
    VerifierProgram.Costs.seq (VerifierProgram.Costs.grindP _) (fun _ _ ↦
      VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun _ _ ↦
      VerifierProgram.Costs.seq (packRounds _ _) (fun r hr ↦ ?_) ?_) ?_) ?_) ?_) ?_
  · obtain ⟨value, point⟩ := r
    refine VerifierProgram.Costs.seq (sumcheckCost 4 (by decide) _ _) (fun r _ ↦ ?_) ?_
    · obtain ⟨localPoint, value⟩ := r
      refine VerifierProgram.Costs.seq (VerifierProgram.Costs.readN 3) (fun _ _ ↦
          VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
            VerifierProgram.Costs.seq (small_grind 2 (by decide)) (fun _ _ ↦
            VerifierProgram.Costs.seq VerifierProgram.Costs.sampleE (fun _ _ ↦ hr) ?_) ?_) ?_) ?_
      all_goals simp only [layerCost, List.length_replicate, hr4, hr3]
      all_goals omega
    · simp only [layerCost, List.length_replicate, hr4, hr3]
      omega
  all_goals simp only [layerCost, hr4, hr3]; omega

/-- The Keccak layers keep the claim's point length. -/
theorem layers (logSteps : ℕ) : ∀ (steps : List ℕ) (claim : KeccakClaim),
    VerifierProgram.Costs height (keccakLayers logSteps steps claim)
      (steps.length * layerCost claim.point.length)
      fun c ↦ c.point.length = claim.point.length
  | [], _ => rfl
  | s :: ss, claim => by
    refine VerifierProgram.Costs.seq (layer logSteps s claim) (fun c hc ↦
      (layers logSteps ss c).mono (by
        rw [hc]; simp only [List.length_cons, Nat.succ_mul]; omega) fun _ h ↦ h.trans hc) ?_
    simp only [List.length_cons, Nat.succ_mul]; omega

/-- Opening `q_keccak`: a sumcheck over the slot. -/
theorem opening (logSteps : ℕ) (claim : KeccakClaim) (first count : ℕ) (value : E) :
    VerifierProgram.Costs height (keccakOpen logSteps claim first count value)
      (qkeccakSlotBits * shortRoundCost 3) fun _ ↦ True :=
  VerifierProgram.Costs.seq (sumcheckCost 3 (by decide) _ _) (fun _ _ ↦ trivial)
    (by simp only [List.length_replicate]; omega)

/-- **The Keccak reduction** at an instance point of at most `30` coordinates. -/
theorem verifyReduction (logSteps : ℕ) (inst output : List E) (hi : inst.length ≤ 30) :
    VerifierProgram.Costs height (verifyKeccak logSteps inst output) (reductionCost 27) fun _ ↦
        True := by
  have hL : (inst.drop 4).length + keccakSegmentBits ≤ 27 := by
    simp only [List.length_drop, keccakSegmentBits]
    have : log2Ceil keccakSegments = 1 := by decide
    omega
  have h1 : 1 < keccakSegments := by decide
  have hr3 : shortRoundCost 3 = 6 := rfl
  unfold verifyKeccak
  simp only [h1, ↓reduceIte]
  refine VerifierProgram.Costs.seq (small_grind _ (by decide)) (fun _ _ ↦
    VerifierProgram.Costs.seq (VerifierProgram.Costs.sampleN _) (fun segment hseg ↦
      VerifierProgram.Costs.seq
    (VerifierProgram.Costs.sampleN _) (fun _ _ ↦ VerifierProgram.Costs.seq
        VerifierProgram.Costs.readE (fun committed _ ↦ ?_) ?_)
    ?_) ?_) ?_
  · have hpl : (inst.drop 4 ++ segment).length ≤ 27 := by
      rw [List.length_append, hseg]; exact hL
    have hlay : keccakDepth * layerCost (inst.drop 4 ++ segment).length ≤
        keccakDepth * layerCost 27 := by
      refine Nat.mul_le_mul_left _ ?_
      unfold layerCost
      have := Nat.mul_le_mul_right (shortRoundCost 3) hpl
      omega
    refine VerifierProgram.Costs.seq (layers logSteps (List.range keccakDepth) _)
      (fun claim _ ↦ VerifierProgram.Costs.seq (opening logSteps _ 1 _ _) (fun r _ ↦
        VerifierProgram.Costs.seq VerifierProgram.Costs.readE (fun word _ ↦
            VerifierProgram.Costs.seq
          (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦ VerifierProgram.Costs.seq
              (VerifierProgram.Costs.pure0 _)
            (fun outputs _ ↦ VerifierProgram.Costs.seq (sumcheckCost 3 (by decide) _ _) (fun r2 _ ↦
              VerifierProgram.Costs.seq (opening logSteps _ 0 _ _) (fun r3 _ ↦
                VerifierProgram.Costs.seq (VerifierProgram.Costs.readN kBits) (fun slices _ ↦
                  VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
                      trivial)
                    (Nat.zero_le _)) ?_) ?_) ?_) (Nat.zero_le _)) (Nat.zero_le _)) ?_) ?_) ?_
    all_goals simp only [reductionCost, keccakFirstClaim, List.length_range, List.length_replicate,
      hr3] at hlay ⊢
    all_goals omega
  all_goals simp only [reductionCost, hr3]; omega

theorem phase (layout : Layout) (claims : List ColumnClaim)
    (hc : ClaimsShort claims) :
    VerifierProgram.Costs height (keccakPhaseClaims layout claims) (reductionCost 27) fun _ ↦
        True := by
  exact VerifierProgram.Costs.seq (VerifierProgram.Costs.require (n := 0) _) (fun _ _ ↦
      VerifierProgram.Costs.seq
    (verifyReduction _ _ _ (headD_filter_short claims hc)) (fun _ _ ↦ trivial) le_rfl)
    (Nat.zero_le _)

theorem executionCost (ev : List K → List E → E → VerifierProgram Unit)
    (hev : ∀ w p v, VerifierProgram.Costs costHeight (ev w p v) 0 fun _ ↦ True)
    (bytecode : List K) (publicInput : Digest256) :
    VerifierProgram.Costs costHeight (verifyExecutionClaims ev bytecode publicInput) totalCost
      fun _ ↦ True := by
  unfold totalCost
  refine VerifierProgram.Costs.seq (costs_readSizes bytecode) (fun p hp ↦ ?_) (by omega)
  obtain ⟨layout, logInverseRate⟩ := p
  obtain ⟨hl, -, -, -, hmax⟩ := hp
  refine VerifierProgram.Costs.seq (costs_commitStack _ _ fun levels h ↦ (ladder_cost _ _ levels
      h).2.1) (fun _ _ ↦ VerifierProgram.Costs.seq (costs_readOod _ hmax) (fun ood _ ↦
    VerifierProgram.Costs.seq (costs_verifyBusBalance_le ev hev hl) (fun bus hbus ↦
        VerifierProgram.Costs.seq
      (costs_tablePhase hl bus hbus) (fun claims hcl ↦ VerifierProgram.Costs.seq
        (costs_publicInputPhase layout publicInput) (fun publicClaims hpc ↦
          VerifierProgram.Costs.seq (phase layout _ ?_) (fun r _ ↦ ?_) ?_) ?_)
              ?_) ?_) ?_) ?_
  · intro c hc hcol
    rcases List.mem_append.mp hc with hc | hc
    · exact hcl c hc hcol
    · exact hpc c hc hcol
  · obtain ⟨claims', keccakPoint, keccakSlices⟩ := r
    refine VerifierProgram.Costs.seq (costs_ringSwitch keccakPoint keccakSlices) (fun r _ ↦ ?_) ?_
    · obtain ⟨ringTarget, ringWeight⟩ := r
      exact costs_verifyStackedOpening _ _ _ whirBound fun levels h ↦
        ⟨(ladder_cost _ _ levels h).1, (ladder_cost _ _ levels h).2.2.1,
          (ladder_cost _ _ levels h).2.2.2⟩
    · omega
  all_goals omega

theorem programCost (bytecode : List K) (publicInput : Digest256) :
    (leanVmVerifierProgram bytecode publicInput).CostLE costHeight totalCost := by
  rw [leanVmProgram_eq]
  exact VerifierProgram.Costs.seq
    (executionCost _ costs_computedBytecodeValue bytecode publicInput) (fun _ _ ↦
      trivial) le_rfl

/-- The native oracle bound for every bytecode, public input and proof. This includes
rejected proofs. The original arbitrary verifier and proof inputs are unchanged. -/
theorem queryBound (bytecode : List K) (input : Digest256) (proof : Proof) :
    IsTotalQueryBound (verifierComp (leanVmSeed bytecode input) (leanVmVerifierProgram bytecode input) proof)
      13102 := by
  have bound := isTotalQueryBound_verifierComp (programCost bytecode input) (leanVmSeed bytecode input) proof
  have price : totalCost = 52400 := by decide
  have seed : (leanVmSeed bytecode input).hs.length = 1 := rfl
  rw [seed, price] at bound
  exact bound

theorem cost_comparison : totalCost = 52400 ∧ leanVmCost = totalCost + 2425 := by decide

end AnnexC.NativeQueryBudget
