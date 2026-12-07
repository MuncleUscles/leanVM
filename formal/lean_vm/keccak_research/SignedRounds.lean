module

public import VerifierBound
public import PackedEvaluation

/-! A refinement of the native compressed sumchecks by signed KoalaBear⁵
arithmetic. It retains the upstream native message, sample and opening interfaces.
This describes a candidate gate implementation, with program equality proved at
the pin. The native projection, final checks and Fiat–Shamir are outside the circuit. -/

@[expose] public section
namespace AnnexC.SignedRounds

open AnnexC.Interactive AnnexC.PackedEvaluation AnnexC.VerifierBound AnnexC.Native
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

private theorem sum_correct (xs : List E) (x : E) :
    (xs.map encode).foldl addWords (encode x) = encode (xs.foldl (· + ·) x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simpa only [List.map_cons, List.foldl_cons, add_correct] using ih (x+y)

/-- Read the native compressed packet and reconstruct the missing coefficient
entirely with signed wires. The equality weight was fixed in an earlier round. -/
noncomputable def readRound (count : Nat) (v : Wires) : Option E → VerifierProgram (List Wires)
  | none => do
    let c ← VerifierProgram.readScalar
    let tail ← VerifierProgram.readScalars (count-2)
    VerifierProgram.grindProofOfWork (grindingBits (count-1))
    let wires := tail.map encode
    return encode c :: addWords v (wires.foldl addWords (encode 0)) :: wires
  | some a => do
    let tail ← VerifierProgram.readScalars (count-1)
    VerifierProgram.grindProofOfWork (grindingBits (count-1+1))
    let wires := tail.map encode
    return addWords v (mulWords (encode a) (wires.foldl addWords (encode 0))) :: wires

theorem readRound_eq (count : Nat) (v : E) (mode : Option E) :
    readRound count (encode v) mode = (sumcheckRoundPoly count v mode).bind
      (fun m => VerifierProgram.ret (m.map encode)) := by
  cases mode <;> simp only [readRound, sumcheckRoundPoly, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc, VerifierProgram.ret_bind,
    List.map_cons, sum_correct, add_correct, mul_correct, sumE]

/-- Every updated claim stays on signed wires until the final scalar is returned. -/
noncomputable def rounds (v : Wires) (count : Nat) : List (Option E) → VerifierProgram (List E × E)
  | [] => VerifierProgram.ret ([],decode v)
  | mode :: ms => do
    let m ← readRound count v mode
    let x ← VerifierProgram.sampleChallenge
    let r ← rounds (horner m (encode x)) count ms
    return (x::r.1,r.2)

theorem rounds_eq (count : Nat) (ms : List (Option E)) (v : E) :
    rounds (encode v) count ms = sumcheck v count ms := by
  induction ms generalizing v with
  | nil => simp only [rounds, sumcheck, decode_encode, VerifierProgram.pure_eq]
  | cons mode ms ih =>
    simp only [rounds, sumcheck, readRound_eq, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      VerifierProgram.bind_assoc, VerifierProgram.ret_bind, horner_correct, ih]

noncomputable def layer (P step : Nat) (claim : KeccakClaim) : VerifierProgram KeccakClaim := do
  let product ← VerifierProgram.readScalars productBits
  VerifierProgram.require (projectedOf claim product + iotaOf P step claim * sumE claim.mu = claim.value)
  VerifierProgram.grindProofOfWork (grindingBits (productBits-1))
  let s ← VerifierProgram.sampleChallenge
  let packed ← rounds (horner (product.map encode) (encode s)) 3 (claim.point.map some)
  let pos ← rounds (encode packed.2) 4 (List.replicate keccakLocalBits none)
  layerTail claim s (packed.2,packed.1) pos

theorem layer_eq (P step : Nat) (claim : KeccakClaim) :
    layer P step claim = verifyKeccakLayer (P+4) step claim := by
  rw [verifyKeccakLayer_eq, layerProg, layer]
  simp only [horner_correct, rounds_eq, sumcheck_eq_keccakPackRounds, VerifierProgram.bind_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

noncomputable def layers (P : Nat) : List Nat → KeccakClaim → VerifierProgram KeccakClaim
  | [], c => VerifierProgram.ret c
  | step::steps, c => (layer P step c).bind (layers P steps)

theorem layers_eq (P : Nat) (steps : List Nat) (c : KeccakClaim) :
    layers P steps c = keccakLayers (P+4) steps c := by
  induction steps generalizing c with
  | nil => rfl
  | cons step steps ih =>
    simp only [layers, keccakLayers, layer_eq, VerifierProgram.bind_eq]
    exact congrArg _ (funext ih)

noncomputable def openSlots (h : Nat) (claim : KeccakClaim) (first count : Nat) (v : E) :
    VerifierProgram (List E × List E × E) := do
  let x ← rounds (encode v) 3 (List.replicate qkeccakSlotBits none)
  return (x.1,(foldAll x.1 (keccakSlotWeights h claim first count)).headD [],x.2)

theorem openSlots_eq (h : Nat) (c : KeccakClaim) (f n : Nat) (v : E) :
    openSlots h c f n v = keccakOpen h c f n v := by
  rw [keccakOpen_eq, openSlots, rounds_eq]; rfl

noncomputable def verifier (P : Nat) (inst output : List E) : VerifierProgram Result := do
  let h := P+4
  let seg ← VerifierProgram.sampleChallenges keccakSegmentBits
  let lanes ← VerifierProgram.sampleChallenges keccakLaneBits
  let committed ← VerifierProgram.readScalar
  let first := firstClaim inst seg lanes output committed
  let c ← layers P (List.range keccakDepth) first
  let x ← openSlots h first 1 (keccakSegments-1) committed
  let word ← VerifierProgram.readScalar
  VerifierProgram.require (x.2.1.headD 0 * word = x.2.2)
  let y ← rounds (encode c.value) 3 (List.replicate 4 none)
  let z ← openSlots h c 0 keccakSegments y.2
  let slices ← VerifierProgram.readScalars kBits
  VerifierProgram.require (multilinearEval c.mu y.1 * dot z.2.1 slices = z.2.2)
  return ([⟨qkeccak,inst ++ x.1,word⟩],y.1 ++ c.point.take (h-4) ++ z.1,slices)

/-- Equality of entire verifier programs, including their transcript behavior.
Only product evaluation and compressed sumcheck arithmetic are replaced. -/
theorem verifier_eq (P : Nat) (inst output : List E) :
    verifier P inst output = verifyKeccak (P+4) inst output := by
  rw [verifyKeccak_eq, gkrProg, verifier]
  simp only [layers_eq, openSlots_eq, rounds_eq, inputTail, VerifierProgram.bind_eq, VerifierProgram.pure_eq]

def badPath (h : Nat) (col : Nat → K) (out : Nat → KeccakState) : Prop :=
  ∃ (msg : List UInt8) (path : List (Fin (2^h))) (digest : Digest256),
    Trace.replay msg (path.map (row h col out)) = some digest ∧ digest ≠ keccak256 msg

/-- One bound for the event that the fixed table permits any incorrect padded
message path and all returned openings hold. The number of messages is arbitrary. -/
theorem shared_table_bound (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (S : Strategy) (history : List Ev) :
    expect S ((VerifierProgram.sampleChallenges (P+4)).bind (fun inst =>
      verifier P inst (reported (P+4) out inst))) history
      (fun r _ => indE (openings (P+4) col r ∧ badPath (P+4) col out)) ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  simp only [verifier_eq]
  by_cases bad : badPath (P+4) col out
  · simp only [bad, and_true]
    obtain ⟨msg,path,digest,ok,wrong⟩ := bad
    exact wrong_digest_bound P col out path ok wrong S history
  · simp only [bad, and_false, indE_of_not not_false, expect_zero]
    exact zero_le

end AnnexC.SignedRounds
