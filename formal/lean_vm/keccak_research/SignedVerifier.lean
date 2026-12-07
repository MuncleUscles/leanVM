module

public import SignedArithmetic

/-! The value computations and scalar equalities of Annex C on signed
KoalaBear⁵ wires, with the original verifier's native transcript interface.
Layout and mask indexing use only public natural-number constants. -/

@[expose] public section
namespace AnnexC.SignedVerifier

open AnnexC.PackedEvaluation AnnexC.SignedArithmetic AnnexC.VerifierBound AnnexC.Interactive
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal

/-- Challenges are retained as native transcript data. Dynamic field values
and arithmetic weights live on wires. -/
structure Claim where
  value : Wires
  mu : List Wires
  point : List E
  weights : List Wires

noncomputable def liftClaim (c : KeccakClaim) : Claim :=
  ⟨encode c.value, words c.mu, c.point, words c.weights⟩

noncomputable def rounds (v : Wires) (count : Nat) : List (Option E) → VerifierProgram (List E × Wires)
  | [] => .ret ([],v)
  | mode :: ms => do
    let m ← SignedRounds.readRound count v mode
    let x ← VerifierProgram.sampleChallenge
    let r ← rounds (horner m (encode x)) count ms
    return (x::r.1,r.2)

theorem rounds_eq (count : Nat) (ms : List (Option E)) (v : E) :
    rounds (encode v) count ms = (sumcheck v count ms).bind fun r => .ret (r.1,encode r.2) := by
  induction ms generalizing v with
  | nil => rfl
  | cons mode ms ih =>
    simp only [rounds,sumcheck,SignedRounds.readRound_eq,VerifierProgram.bind_eq,
      VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind,horner_correct,ih]

noncomputable def first (pt seg lanes : List E) (output : List Wires) (committed : Wires) : Claim :=
  let e := eqWeights (words lanes)
  let w := (List.range keccakBits).map fun j => mulWords (e.getD (j/64) zero) (encode (eOfNat (2^(j%64))))
  let v := mulWords ((eqWeights (words seg)).getD (keccakSegments-1) zero) (dotW (e.take 25) output)
  ⟨addWords committed v,eqWeights (words (pt.take 4)),pt.drop 4 ++ seg,w⟩

theorem first_eq (pt seg lanes output : List E) (c : E) :
    first pt seg lanes (words output) (encode c) = liftClaim (firstClaim pt seg lanes output c) := by
  simp only [first,liftClaim,firstClaim,firstWeights,eqWeights_eq,zero,words,get_map,
    ← List.map_take,SignedArithmetic.dot_eq,mul_correct,add_correct,List.map_map,Function.comp_def]

noncomputable def layer (P step : Nat) (c : Claim) : VerifierProgram Claim := do
  let product ← VerifierProgram.readScalars productBits
  checkEq (addWords (project c.mu (words product))
    (mulWords (iota P step (words c.point) c.weights) (sum c.mu))) c.value
  VerifierProgram.grindProofOfWork (grindingBits (productBits-1))
  let s ← VerifierProgram.sampleChallenge
  let mu := instanceWeights (encode s)
  let k := sum mu
  let pack ← rounds (horner (words product) (encode s)) 3 (c.point.map some)
  let pos ← rounds pack.2 4 (List.replicate keccakLocalBits none)
  let t ← VerifierProgram.readScalars 3
  let v := fun i => (words t).getD i zero
  let eq := eqWeights (words pos.1)
  checkEq (mulWords (dotW (eq.take keccakBits) c.weights)
    (addWords (mulWords k (v 0)) (mulWords (addWords k (v 1)) (v 2)))) pos.2
  VerifierProgram.grindProofOfWork (grindingBits 2)
  let beta ← VerifierProgram.sampleChallenge
  let b := encode beta
  return ⟨addWords (v 0) (mulWords b (addWords (v 1) (mulWords b (v 2)))),
    mu,pack.1,transposeWeights (batchWeights (words pos.1) b)⟩

theorem layer_eq (P step : Nat) (c : KeccakClaim) :
    layer P step (liftClaim c) = (verifyKeccakLayer (P+4) step c).bind (fun c' => .ret (liftClaim c')) := by
  rw [verifyKeccakLayer_eq, layerProg, layer]
  simp only [liftClaim,project_eq,SignedArithmetic.iota_eq,sum_eq,add_correct,mul_correct,
    check_eq,horner_correct,rounds_eq,sumcheck_eq_keccakPackRounds,layerTail,instance_eq,eqWeights_eq,
    words,← List.map_take,zero,get_map,SignedArithmetic.dot_eq,SignedArithmetic.batch_eq,transpose_eq,
    VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

noncomputable def layers (P : Nat) : List Nat → Claim → VerifierProgram Claim
  | [], c => .ret c
  | step::steps,c => (layer P step c).bind (layers P steps)

theorem layers_eq (P : Nat) (steps : List Nat) (c : KeccakClaim) :
    layers P steps (liftClaim c) = (keccakLayers (P+4) steps c).bind (fun c' => .ret (liftClaim c')) := by
  induction steps generalizing c with
  | nil => rfl
  | cons step steps ih =>
    simp only [layers,keccakLayers,layer_eq,VerifierProgram.bind_eq,
      VerifierProgram.bind_assoc,VerifierProgram.ret_bind,ih]

/-- The slot point and all weight folds are the original layouts for the
input and output openings. Weight arithmetic and the returned value stay on wires. -/
noncomputable def openSlots (h : Nat) (c : Claim) (f n : Nat) (v : Wires) :
    VerifierProgram (List E × List Wires × Wires) := do
  let x ← rounds v 3 (List.replicate qkeccakSlotBits none)
  let table := slotRows h (words c.point) c.weights f n
  return (x.1,(foldRows (words x.1) table).headD [],x.2)

theorem open_eq (h : Nat) (c : KeccakClaim) (f n : Nat) (hfn : f+n ≤ 2) (v : E) :
    openSlots h (liftClaim c) f n (encode v) = (keccakOpen h c f n v).bind
      fun x => .ret (x.1,words x.2.1,encode x.2.2) := by
  rw [keccakOpen_eq,openSlots]
  simp only [rounds_eq,liftClaim,slots_eq h c f n hfn,foldRows_eq,
    VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
  congr 1; funext x
  rw [show ([] : List Wires) = words ([] : List E) by rfl, head_map]

/-- All data-dependent field arithmetic of the GKR verifier, retaining the native
reads and samples. Returned claims use the native wire format for ring switching. -/
noncomputable def verifier (P : Nat) (pt : List E) (output : List Wires) : VerifierProgram Result := do
  let h := P+4
  let seg ← VerifierProgram.sampleChallenges keccakSegmentBits
  let lanes ← VerifierProgram.sampleChallenges keccakLaneBits
  let committed ← VerifierProgram.readScalar
  let start := first pt seg lanes output (encode committed)
  let c ← layers P (List.range keccakDepth) start
  let x ← openSlots h start 1 (keccakSegments-1) (encode committed)
  let word ← VerifierProgram.readScalar
  checkEq (mulWords (x.2.1.headD zero) (encode word)) x.2.2
  let y ← rounds c.value 3 (List.replicate 4 none)
  let z ← openSlots h c 0 keccakSegments y.2
  let slices ← VerifierProgram.readScalars kBits
  checkEq (mulWords (mle c.mu (words y.1)) (dotW z.2.1 (words slices))) z.2.2
  return ([⟨qkeccak,pt ++ x.1,word⟩],y.1 ++ c.point.take (h-4) ++ z.1,slices)

theorem verifier_eq (P : Nat) (pt output : List E) :
    verifier P pt (words output) = verifyKeccak (P+4) pt output := by
  rw [verifyKeccak_eq,gkrProg,verifier]
  have val (c : KeccakClaim) : (liftClaim c).value = encode c.value := rfl
  have mu (c : KeccakClaim) : (liftClaim c).mu = words c.mu := rfl
  have pt' (c : KeccakClaim) : (liftClaim c).point = c.point := rfl
  have mid (c : KeccakClaim) (v : E) := open_eq (P+4) c 1 (keccakSegments-1) (by decide) v
  have inp (c : KeccakClaim) (v : E) := open_eq (P+4) c 0 keccakSegments (by decide) v
  simp only [first_eq,layers_eq,mid,inp,val,mu,pt',rounds_eq,zero,head_map,
    mle_eq,SignedArithmetic.dot_eq,mul_correct,check_eq,inputTail,VerifierProgram.bind_eq,
    VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

theorem shared_table_bound (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (S : Strategy) (history : List Ev) :
    expect S ((VerifierProgram.sampleChallenges (P+4)).bind (fun pt =>
      verifier P pt (words (Native.reported (P+4) out pt)))) history
      (fun r _ => indE (openings (P+4) col r ∧ SignedRounds.badPath (P+4) col out)) ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  simpa only [verifier_eq,SignedRounds.verifier_eq] using SignedRounds.shared_table_bound P col out S history

theorem canonical_word (w : Wires) (hw : canonical w) : encode (decode w) = w := by
  obtain ⟨x,hx,_⟩ := (canonical_iff w).mp hw
  rw [← hx,decode_encode]

/-- Check raw public output words at the boundary, before entering the protocol. -/
noncomputable def checkedVerifier (P : Nat) (pt : List E) (output : List Wires) :
    VerifierProgram Result := by
  classical exact if ∀ w ∈ output, canonical w then verifier P pt output else .fail

theorem checkedVerifier_eq (P : Nat) (pt : List E) (output : List Wires) :
    checkedVerifier P pt output =
      (open Classical in if ∀ w ∈ output, canonical w then
        verifyKeccak (P+4) pt (output.map decode) else .fail) := by
  classical
  by_cases ok : ∀ w ∈ output, canonical w
  · have repr : words (output.map decode) = output := by
      rw [words,List.map_map]
      exact (List.map_congr_left (g := id) (fun w hw => canonical_word w (ok w hw))).trans (List.map_id _)
    rw [checkedVerifier,ite_eq_left ok,ite_eq_left ok,← verifier_eq,repr]
  · simp only [checkedVerifier,ite_eq_right ok]

structure WireProver where
  scalar : List Ev → Wires
  word : List Ev → Word

noncomputable def WireProver.decoded (W : WireProver) : Strategy where
  msg h := decode (W.scalar h)
  word := W.word

open Classical in
/-- A read accepts any 128 target-field values that satisfy the signed-bit
equations. Malformed words reject at their first use. A successful read records
the native word to preserve the original interactive transcript. -/
noncomputable def rawExpect {α : Type} (W : WireProver) (pay : α → List Ev → ℝ≥0∞) :
    VerifierProgram α → List Ev → ℝ≥0∞
  | .ret a,h => pay a h
  | .fail,_ => 0
  | .read k,h => if canonical (W.scalar h) then
      let x := decode (W.scalar h)
      rawExpect W pay (k x) (h ++ [.read x]) else 0
  | .sample k,h => avgE fun x => rawExpect W pay (k x) (h ++ [.sample x])
  | .grind n k,h => rawExpect W pay k (h ++ [.grind n])
  | .commit ht w k,h => rawExpect W pay k (h ++ [.commit ht w (W.word h)])
  | .query i ps k,h => match answer h i ps with
    | none => 0
    | some rows => rawExpect W pay (k rows) (h ++ [.query rows])

theorem raw_le {α : Type} (W : WireProver) (pay : α → List Ev → ℝ≥0∞) (p : VerifierProgram α)
    (h : List Ev) : rawExpect W pay p h ≤ expect W.decoded p h pay := by
  induction p generalizing h with
  | ret | fail => exact le_rfl
  | read k ih =>
    rw [rawExpect]
    split
    · exact ih _ _
    · exact zero_le
  | sample k ih => exact avgE_mono fun x => ih x _
  | grind n k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [rawExpect,expect,evaluate]
    cases answer h i ps <;> first | exact le_rfl | exact ih _ _

noncomputable def honestEncoding (S : Strategy) : WireProver :=
  ⟨fun h => encode (S.msg h),S.word⟩

theorem encoding_ok (x : E) : canonical (encode x) :=
  (canonical_iff _).mpr ⟨x,rfl,fun _ e => encode_injective e⟩

/-- Every native strategy has a wire strategy with exactly the same expected
payoff at every history. This covers positive acceptance and rejection alike. -/
theorem raw_exact {α : Type} (S : Strategy) (pay : α → List Ev → ℝ≥0∞) (p : VerifierProgram α)
    (h : List Ev) : rawExpect (honestEncoding S) pay p h = expect S p h pay := by
  induction p generalizing h with
  | ret | fail => rfl
  | read k ih =>
    simp only [rawExpect,honestEncoding,encoding_ok,ite_true,decode_encode]
    exact ih _ _
  | sample k ih => exact congrArg avgE (funext fun x => ih x _)
  | grind n k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [rawExpect,expect,evaluate]
    cases answer h i ps <;> first | rfl | exact ih _ _

/-- Direct public-coin bound for arbitrary target-field prover words. Each read is
constrained by w²=1 and every scalar check is a conjunction of wire equalities. -/
theorem constrained_table_bound (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (W : WireProver) (history : List Ev) :
    rawExpect W (fun r _ => indE (openings (P+4) col r ∧ SignedRounds.badPath (P+4) col out))
      ((VerifierProgram.sampleChallenges (P+4)).bind (fun pt =>
        checkedVerifier P pt (words (Native.reported (P+4) out pt)))) history ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  have pub (xs : List E) : ∀ w ∈ words xs, canonical w := by
    intro w hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact encoding_ok x
  simp only [checkedVerifier,ite_eq_left (pub _)]
  exact (raw_le W _ _ _).trans (shared_table_bound P col out W.decoded history)

end AnnexC.SignedVerifier
