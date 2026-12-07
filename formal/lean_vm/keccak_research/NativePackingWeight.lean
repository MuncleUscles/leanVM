import SubmittedPackingWeight
import SignedVerifier

/-! Native binding at d3228718029c792de015f75f469624ba2ac8f080. The verifier
forms the weights at Statement/Verifier/Keccak.lean:90–96,115–117; its local χ
check and quadratic batch follow at lines 124–137. The signed representation
uses the two native 64-bit limbs with 128 Boolean sign wires over KoalaBear⁵. -/
namespace AnnexC.NativePackingWeight
open B_0e9eee224bb0e97c014be04d7f517877d8423855b4d47fa88f6b086c41268211.AnnexC
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open AnnexC.PackedEvaluation

private theorem table (s a : E) (n : Nat) : PackingWeight.powersFrom a s n = powersFrom a s n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [PackingWeight.powersFrom,powersFrom,ih]

/-- The selected bundle's instructions on the production field are the original list
program. This uses all sixteen checked literal masks and the exact power table. -/
theorem transcription (s : E) : PackingWeight.verifierWeights s = keccakInstanceWeights s := by
  unfold PackingWeight.verifierWeights keccakInstanceWeights powers
  rw [table]
  rfl

theorem weight_sum_ne_zero (s : E) : sumE (keccakInstanceWeights s) ≠ 0 := by
  have h := PackingWeight.deployed.2 E card_E s 0 0 0 0 0 0
  rw [transcription] at h
  exact h.1

/-- The inverse can be supplied as an untrusted canonical signed word. Multiplication
by the native packing weight admits exactly one such word for every challenge. -/
theorem unique_signed_inverse (s : E) :
    ∃! inv : Wires, canonical inv ∧
      mulWords (encode (sumE (keccakInstanceWeights s))) inv = encode 1 := by
  let k := sumE (keccakInstanceWeights s)
  have hk : k ≠ 0 := weight_sum_ne_zero s
  refine ⟨encode k⁻¹, ⟨SignedVerifier.encoding_ok _,?_⟩,?_⟩
  · change mulWords (encode k) (encode k⁻¹) = encode 1
    rw [mul_correct,mul_inv_cancel₀ hk]
  · rintro w ⟨hw,left⟩
    rw [← SignedVerifier.canonical_word w hw,mul_correct] at left
    have rel : k * decode w = 1 := encode_injective left
    have inv : decode w = k⁻¹ := calc
      decode w = k⁻¹*(k*decode w) := by rw [← mul_assoc,inv_mul_cancel₀ hk,one_mul]
      _ = k⁻¹ := by rw [rel,mul_one]
    rw [← SignedVerifier.canonical_word w hw,inv]

theorem verifier_chi_batch (s w t0 t1 t2 beta value : E) :
    let k := sumE (keccakInstanceWeights s)
    (w*(k*t0+(k+t1)*t2) = value ↔ w*(t0/k+(1+t1/k)*(t2/k)) = value/k^2) ∧
    (t0+beta*(t1+beta*t2))/k = t0/k+beta*(t1/k+beta*(t2/k)) := by
  have h := PackingWeight.deployed.2 E card_E s w t0 t1 t2 beta value
  rw [transcription] at h
  exact h.2.2.2

open LeanVM.Protocol.Compile

private theorem same_guard (s w t0 t1 t2 v : E) :
    let k := sumE (keccakInstanceWeights s)
    (w*(t0/k+(1+t1/k)*(t2/k)) = v/k^2) = (w*(k*t0+(k+t1)*t2) = v) :=
  propext (verifier_chi_batch s w t0 t1 t2 0 v).1.symm

private theorem same_batch (s t0 t1 t2 b : E) :
    let k := sumE (keccakInstanceWeights s)
    k*(t0/k+b*(t1/k+b*(t2/k))) = t0+b*(t1+b*t2) := by
  dsimp only
  rw [← (verifier_chi_batch s 0 t0 t1 t2 b 0).2]
  field_simp [weight_sum_ne_zero s]

/-- Pinned verifier layer with the χ check and β output written in normalized
coordinates. Reads, samples, proof-of-work checks and row openings are identical. -/
noncomputable def normalizedLayer (logSteps step : ℕ) (claim : KeccakClaim) : VerifierProgram KeccakClaim := do
  let packBits := logSteps - 4
  -- 1] The product polynomial: the claim's weighted sum of the packs' unprojected chi.
  let product ← VerifierProgram.readScalars productBits
  let projected := sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
  -- iota flips known positions of lane 0 in every instance.
  let segments := eqKernel (claim.point.drop packBits)
  let iota := sumE ((List.range keccakSegments).map fun segment ↦
    let constant := keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  VerifierProgram.require (projected + iota * sumE claim.mu = claim.value)
  -- 2] At a random point a pack is one field element, and the polynomial's value a sumcheck
  -- claim. The polynomial has degree `productBits - 1`.
  VerifierProgram.grindProofOfWork (grindingBits (productBits - 1))
  let s ← VerifierProgram.sampleChallenge
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  -- 3] The pack and the segment: an equality-mode round per coordinate of the claim's point.
  let (point, value) ← sumcheck (polyEval product s) 3 (claim.point.map some)
  -- 4] The bit position: `Σ_j w[j] (κ T[j] + (κ + T[j + 1]) T[j + 2])`.
  let (localPoint, value) ← sumcheck value 4 (List.replicate keccakLocalBits none)
  let t ← VerifierProgram.readScalars 3
  let eq := eqKernel localPoint
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  VerifierProgram.require
    (dot (eq.take keccakBits) claim.weights * (t0/kappa + (1+t1/kappa)*(t2/kappa)) = value/kappa^2)
  -- 5] `t[k] = Σ_j eq[j] T[j + k]`: one claim on the state before chi, then on the round's
  -- input through the linear map. The next claim is quadratic in `beta`.
  VerifierProgram.grindProofOfWork (grindingBits 2)
  let beta ← VerifierProgram.sampleChallenge
  let weights := (List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  return ⟨kappa*(t0/kappa+beta*(t1/kappa+beta*(t2/kappa))), mu, point, keccakLinearTranspose weights⟩

theorem layer_eq (n j : Nat) (c : KeccakClaim) : normalizedLayer n j c = verifyKeccakLayer n j c := by
  simp only [normalizedLayer,verifyKeccakLayer,same_guard,same_batch]

noncomputable def normalizedLayers (logSteps : Nat) : List Nat → KeccakClaim → VerifierProgram KeccakClaim
  | [], c => return c
  | j :: js, c => do
    let c ← normalizedLayer logSteps j c
    normalizedLayers logSteps js c

private theorem layers_eq (h : Nat) (js : List Nat) (c : KeccakClaim) :
    normalizedLayers h js c = keccakLayers h js c := by
  induction js generalizing c with
  | nil => rfl
  | cons j js ih => simp only [normalizedLayers,keccakLayers,layer_eq,ih]

noncomputable def normalizedVerifier (logSteps : ℕ) (inst output : List E) : VerifierProgram
    (List ColumnClaim × List E × List E) := do
  let packBits := logSteps - 4
  -- One message, the segment then the lane: the first claim is multilinear in them.
  VerifierProgram.grindProofOfWork (grindingBits (keccakSegmentBits + keccakLaneBits))
  let segment ← VerifierProgram.sampleChallenges keccakSegmentBits
  let lanePoint ← VerifierProgram.sampleChallenges keccakLaneBits
  let committed ← if 1 < keccakSegments then VerifierProgram.readScalar else pure 0
  let first := keccakFirstClaim inst segment lanePoint output committed
  let claim ← normalizedLayers logSteps (List.range keccakDepth) first
  -- The committed outputs, whose instance weights are an eq already: slice 0 holds the slot's
  -- weight, the others `x^z` times it.
  let outputs ← if 1 < keccakSegments then do
      let (slot, weights, value) ← keccakOpen logSteps first 1 (keccakSegments - 1) committed
      let word ← VerifierProgram.readScalar
      VerifierProgram.require (weights.headD 0 * word = value)
      pure [(⟨qkeccak, inst ++ slot, word⟩ : ColumnClaim)]
    else pure []
  -- The inputs: the instances of a pack first, then the slot.
  let (low, value) ← sumcheck claim.value 3 (List.replicate 4 none)
  let (slot, weights, value) ← keccakOpen logSteps claim 0 keccakSegments value
  let slices ← VerifierProgram.readScalars kBits
  VerifierProgram.require (multilinearEval claim.mu low * dot weights slices = value)
  return (outputs, low ++ claim.point.take packBits ++ slot, slices)

/-- The complete original Annex C verification program executes both 12-round
segments, with exactly the same behavior and output for every transcript. -/
theorem verifier_eq (h : Nat) (pt out : List E) :
    normalizedVerifier h pt out = verifyKeccak h pt out := by
  simp only [normalizedVerifier,verifyKeccak,layers_eq]

open AnnexC.SignedArithmetic AnnexC.VerifierBound AnnexC.Interactive
open LeanVM.Semantics LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

/-- The normalized complete program inherits the fixed-commitment padded-path
bound. The nonvanishing result introduces no additional exceptional event. -/
theorem padded_path_bound (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (S : Strategy) (history : List Ev) :
    expect S ((VerifierProgram.sampleChallenges (P+4)).bind (fun pt =>
      normalizedVerifier (P+4) pt (Native.reported (P+4) out pt))) history
      (fun r _ => indE (openings (P+4) col r ∧ SignedRounds.badPath (P+4) col out)) ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  simpa only [verifier_eq,SignedVerifier.verifier_eq] using SignedVerifier.shared_table_bound P col out S history

end AnnexC.NativePackingWeight
