import Mathlib.Data.List.Basic
import Mathlib.Algebra.Ring.Defs

namespace AnnexCTranscript

-- leanEthereum/leanVM@d3228718029c792de015f75f469624ba2ac8f080, formal/Statement/.
-- Verifier/Transcript.lean:107-172. A query returns base-field words, while reads
-- and challenges are extension-field scalars. Keep them distinct in the program.
inductive Program (E K : Type) (α : Type) : Type where
  | ret (a : α)
  | fail
  | read (k : E → Program E K α)
  | sample (k : E → Program E K α)
  | grind (bits : Nat) (k : Program E K α)
  | commit (height width : Nat) (k : Program E K α)
  | query (i : Nat) (positions : List Nat) (k : List (List K) → Program E K α)

namespace Program
variable {E K α β : Type}

def bind : Program E K α → (α → Program E K β) → Program E K β
  | .ret a, f => f a
  | .fail, _ => .fail
  | .read k, f => .read (fun x => (k x).bind f)
  | .sample k, f => .sample (fun x => (k x).bind f)
  | .grind n k, f => .grind n (k.bind f)
  | .commit h w k, f => .commit h w (k.bind f)
  | .query i ps k, f => .query i ps (fun r => (k r).bind f)

instance : Monad (Program E K) where
  pure := .ret
  bind := bind

theorem pure_eq (a : α) : (pure a : Program E K α) = .ret a := rfl

theorem bind_eq (p : Program E K α) (k : α → Program E K β) : p >>= k = p.bind k := rfl

def Returns (post : α → Prop) : Program E K α → Prop
  | .ret a => post a
  | .fail => True
  | .read k | .sample k => ∀ x, Returns post (k x)
  | .grind _ k | .commit _ _ k => Returns post k
  | .query _ _ k => ∀ rows, Returns post (k rows)

theorem bind_returns {p : Program E K α} {k : α → Program E K β} {pre : α → Prop}
    {post : β → Prop} (hp : Returns pre p) (hk : ∀ a, pre a → Returns post (k a)) :
    Returns post (p.bind k) := by
  induction p with
  | ret a => exact hk a hp
  | fail => trivial
  | read k ih | sample k ih | query _ _ k ih => exact fun x => ih x (hp x)
  | grind _ k ih | commit _ _ k ih => exact ih hp

theorem returns_any (p : Program E K α) : Returns (fun _ => True) p := by
  induction p with
  | ret | fail => trivial
  | read k ih | sample k ih | query _ _ k ih => exact ih
  | grind _ k ih | commit _ _ k ih => exact ih

theorem bind_any (p : Program E K α) (k : α → Program E K β) (post : β → Prop)
    (each : ∀ a, Returns post (k a)) : Returns post (p.bind k) :=
  bind_returns (returns_any p) (fun x _ => each x)

end Program

-- These four operations allow the same algorithm to instantiate the pinned
-- upstream monad in the companion check and the portable free program here.
structure Ops (m : Type → Type) (E : Type) where
  read : m E
  sample : m E
  grind : Nat → m Unit
  equal : E → E → m Unit

def instructions (E K : Type) [DecidableEq E] : Ops (Program E K) E where
  read := .read .ret
  sample := .sample .ret
  grind n := if n = 0 then .ret () else .grind n (.ret ())
  equal a b := if a = b then .ret () else .fail

variable {E : Type} [Semiring E] {m : Type → Type} [Monad m]

def readScalars (op : Ops m E) : Nat → m (List E)
  | 0 => pure []
  | n+1 => do
    let x ← op.read
    let xs ← readScalars op n
    pure (x::xs)

def sampleChallenges (op : Ops m E) : Nat → m (List E)
  | 0 => pure []
  | n+1 => do
    let x ← op.sample
    let xs ← sampleChallenges op n
    pure (x::xs)

-- Keccak.lean:22-36, Verifier/Multilinear.lean:37-66,77-78,99-100,
-- Verifier/Layout.lean:39-65 and LeanVmVerifier.lean:155-160.
def keccakRC : List UInt64 := [
  0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
  0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
  0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

def keccakRho : List ℕ :=
  [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def keccakPi (i : ℕ) : ℕ := i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

def sumE (values : List E) : E := values.foldl (· + ·) 0

def powersFrom (acc base : E) : ℕ → List E
  | 0 => []
  | count + 1 => acc :: powersFrom (acc * base) base count

def powers (base : E) (count : ℕ) : List E := powersFrom 1 base count

def eqKernel (point : List E) : List E :=
  point.foldl (fun out r ↦ out.map (· * (1 + r)) ++ out.map (· * r)) [1]

def foldPairs (r : E) : List E → List E
  | a :: b :: rest => (a * (1 + r) + b * r) :: foldPairs r rest
  | _ => []

def multilinearEval (mle point : List E) : E :=
  (point.foldl (fun cur r ↦ foldPairs r cur) mle).headD 0

def bitLength (n : ℕ) : ℕ := if n = 0 then 0 else Nat.log2 n + 1

def log2Ceil (value : ℕ) : ℕ := bitLength (value - 1)

def dot (left right : List E) : E :=
  (List.zipWith (· * ·) left right).foldl (· + ·) 0

def polyEval (coefficients : List E) (point : E) : E :=
  coefficients.foldr (fun c acc ↦ acc * point + c) 0

def qkeccak : ℕ := 4

def kBits : ℕ := 64

def keccakDepth : ℕ := 12

def keccakSegments : ℕ := 24 / keccakDepth

def keccakSegmentBits : ℕ := log2Ceil keccakSegments

def qkeccakSlotBits : ℕ := log2Ceil (25 * keccakSegments)

def keccakMinStepsLog : ℕ := 9

def keccakBits : ℕ := 1600

def keccakLocalBits : ℕ := 11

def keccakLaneBits : ℕ := 5

def securityBits : ℕ := 125

def grindingBits (numerator : ℕ) : ℕ :=
  (if numerator ≤ 1 then 0 else Nat.log2 (numerator - 1) + 1) - (128 - securityBits)

-- Verifier/Bus.lean:35-60 and Verifier/Keccak.lean:25-45,57-214.
def sumcheckRoundPoly (op : Ops m E) (count : ℕ) (claim : E) : Option E → m (List E)
  | none => do
    let constant ← op.read
    let tail ← readScalars op (count - 2)
    op.grind (grindingBits (count - 1))
    return constant :: (claim + sumE tail) :: tail
  | some eqFactor => do
    let tail ← readScalars op (count - 1)
    op.grind (grindingBits (count - 1 + 1))
    return (claim + eqFactor * sumE tail) :: tail

def sumcheck (op : Ops m E) (claim : E) (count : ℕ) : List (Option E) → m (List E × E)
  | [] => return ([], claim)
  | equality :: equalities => do
    let message ← sumcheckRoundPoly op count claim equality
    let challenge ← op.sample
    let (point, final) ← sumcheck op (polyEval message challenge) count equalities
    return (challenge :: point, final)

def embedBits : ℕ := 24

def productBits : ℕ := 2 * embedBits - 1

def rmfeEmbed : List ℕ :=
  [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246, 0x097cdc,
    0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]

def rmfeProject : List ℕ :=
  [0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7, 0x65cb972e5cb9, 0x5cb972e5cb97,
    0x6690aec7cd21, 0x5d8f9a42bb1f, 0x73485763e690, 0x3750967c6ea1, 0x12cf8dd4259f,
    0x1ba84b3e3750, 0x0ad0c9f715a1, 0x064fb8ad0c9f, 0x456864fb8ad0, 0x400000000000]

structure KeccakClaim (E : Type) where
  value : E
  
  mu : List E
  
  point : List E
  
  weights : List E
  deriving Inhabited

def keccakAlong (j k : ℕ) : ℕ :=
  let lane := j / 64
  let z := j % 64
  64 * ((lane % 5 + k) % 5 + 5 * (lane / 5)) + z

def keccakLinearTranspose (w : List E) : List E :=
  let w := w.toArray
  let g : Array E := (List.range 25).foldl (fun g lane ↦ (List.range 64).foldl (fun g z ↦
    g.setIfInBounds (64 * lane + z)
      (w.getD (64 * keccakPi lane + (z + keccakRho.getD lane 0) % 64) 0)) g)
    (Array.replicate keccakBits 0)
  let columns : Array E := ((List.range 5).flatMap fun x ↦ (List.range 64).map fun z ↦
    sumE ((List.range 5).map fun y ↦ g.getD (64 * (x + 5 * y) + z) 0)).toArray
  (List.range 25).flatMap fun lane ↦ (List.range 64).map fun z ↦
    g.getD (64 * lane + z) 0 + columns.getD (64 * ((lane % 5 + 1) % 5) + z) 0 +
      columns.getD (64 * ((lane % 5 + 4) % 5) + (z + 1) % 64) 0

def keccakInstanceWeights (s : E) : List E :=
  let sPowers := powers s embedBits
  rmfeEmbed.map fun e ↦
    sumE ((List.range embedBits).filterMap fun b ↦
      if e.testBit b then some (sPowers.getD b 0) else none)

def verifyKeccakLayer (op : Ops m E) (logSteps step : ℕ) (claim : KeccakClaim E) : m (KeccakClaim E) := do
  let packBits := logSteps - 4
  let product ← readScalars op productBits
  let projected := sumE ((List.range productBits).map fun c ↦
    sumE ((List.zip claim.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit c then some m else none) * product.getD c 0)
  let segments := eqKernel (claim.point.drop packBits)
  let iota := sumE ((List.range keccakSegments).map fun segment ↦
    let constant := keccakRC.getD (keccakDepth * (segment + 1) - step - 1) 0
    segments.getD segment 0 * sumE ((List.range 64).filterMap fun z ↦
      if constant.toNat.testBit z then some (claim.weights.getD z 0) else none))
  op.equal (projected + iota * sumE claim.mu) claim.value
  op.grind (grindingBits (productBits - 1))
  let s ← op.sample
  let mu := keccakInstanceWeights s
  let kappa := sumE mu
  let (point, value) ← sumcheck op (polyEval product s) 3 (claim.point.map some)
  let (localPoint, value) ← sumcheck op value 4 (List.replicate keccakLocalBits none)
  let t ← readScalars op 3
  let eq := eqKernel localPoint
  let t0 := t.getD 0 0
  let t1 := t.getD 1 0
  let t2 := t.getD 2 0
  op.equal (dot (eq.take keccakBits) claim.weights * (kappa * t0 + (kappa + t1) * t2)) value
  op.grind (grindingBits 2)
  let beta ← op.sample
  let weights := (List.range keccakBits).map fun j ↦
    eq.getD j 0 + beta * (eq.getD (keccakAlong j 4) 0 + beta * eq.getD (keccakAlong j 3) 0)
  return ⟨t0 + beta * (t1 + beta * t2), mu, point, keccakLinearTranspose weights⟩

def keccakLayers (op : Ops m E) (logSteps : ℕ) : List ℕ → KeccakClaim E → m (KeccakClaim E)
  | [], claim => return claim
  | step :: steps, claim => do
    let claim ← verifyKeccakLayer op logSteps step claim
    keccakLayers op logSteps steps claim

def keccakSlotWeights (logSteps : ℕ) (claim : KeccakClaim E) (first count : ℕ) : List (List E) :=
  let segments := eqKernel (claim.point.drop (logSteps - 4))
  let weights := claim.weights.toArray
  let rows : Array (Array E) := (List.range count).foldl (fun rows segment ↦
    (List.range keccakBits).foldl (fun rows j ↦
      rows.modify (25 * (first + segment) + j / 64) fun row ↦
        row.setIfInBounds (j % 64) (segments.getD segment 0 * weights.getD j 0)) rows)
    (Array.replicate (2 ^ qkeccakSlotBits) (Array.replicate 64 0))
  rows.toList.map Array.toList

def keccakOpen (op : Ops m E) (logSteps : ℕ) (claim : KeccakClaim E) (first count : ℕ) (value : E) :
    m (List E × List E × E) := do
  let (slot, value) ← sumcheck op value 3 (List.replicate qkeccakSlotBits none)
  let rows := slot.foldl (fun rows challenge ↦
    (List.range (rows.length / 2)).map fun i ↦
      List.zipWith (fun lo hi ↦ lo + challenge * (lo + hi)) (rows.getD (2 * i) [])
        (rows.getD (2 * i + 1) [])) (keccakSlotWeights logSteps claim first count)
  return (slot, rows.headD [], value)

def keccakFirstClaim (eOfNat : Nat → E) (inst segment lanePoint output : List E) (committed : E) : KeccakClaim E :=
  let lanes := eqKernel lanePoint
  let weights := (List.range keccakBits).map fun j ↦ lanes.getD (j / 64) 0 * eOfNat (2 ^ (j % 64))
  let last := (eqKernel segment).getD (keccakSegments - 1) 0 * dot (lanes.take 25) output
  ⟨committed + last, eqKernel (inst.take 4), inst.drop 4 ++ segment, weights⟩

def outputOpening {C : Type} (column : Nat → List E → E → C) (op : Ops m E)
    (logSteps : Nat) (inst : List E) (first : KeccakClaim E) (committed : E) : m (List C) :=
  if 1 < keccakSegments then do
      let (slot, weights, value) ← keccakOpen op logSteps first 1 (keccakSegments - 1) committed
      let word ← op.read
      op.equal (weights.headD 0 * word) value
      pure [(column qkeccak (inst ++ slot) word)]
    else pure []

def verifyKeccak {C : Type} (column : Nat → List E → E → C) (eOfNat : Nat → E) (op : Ops m E) (logSteps : ℕ) (inst output : List E) : m
    (List C × List E × List E) := do
  let packBits := logSteps - 4
  op.grind (grindingBits (keccakSegmentBits + keccakLaneBits))
  let segment ← sampleChallenges op keccakSegmentBits
  let lanePoint ← sampleChallenges op keccakLaneBits
  let committed ← if 1 < keccakSegments then op.read else pure 0
  let first := keccakFirstClaim eOfNat inst segment lanePoint output committed
  let claim ← keccakLayers op logSteps (List.range keccakDepth) first
  let outputs ← outputOpening column op logSteps inst first committed
  let (low, value) ← sumcheck op claim.value 3 (List.replicate 4 none)
  let (slot, weights, value) ← keccakOpen op logSteps claim 0 keccakSegments value
  let slices ← readScalars op kBits
  op.equal (multilinearEval claim.mu low * dot weights slices) value
  return (outputs, low ++ claim.point.take packBits ++ slot, slices)

inductive Event (E K : Type) where
  | read (x : E)
  | sample (x : E)
  | grind (n : Nat)
  | commit (h w : Nat)
  | query (i : Nat) (positions : List Nat) (rows : List (List K))

inductive Path {E K α : Type} : Program E K α → List (Event E K) → α → Prop where
  | ret (a : α) : Path (.ret a) [] a
  | read {k x es a} : Path (k x) es a → Path (.read k) (.read x :: es) a
  | sample {k x es a} : Path (k x) es a → Path (.sample k) (.sample x :: es) a
  | grind {n k es a} : Path k es a → Path (.grind n k) (.grind n :: es) a
  | commit {h w k es a} : Path k es a → Path (.commit h w k) (.commit h w :: es) a
  | query {i ps k rows es a} : Path (k rows) es a → Path (.query i ps k) (.query i ps rows :: es) a

namespace Path
variable {F K α β : Type}

theorem split_bind (p : Program F K α) (k : α → Program F K β) {es : List (Event F K)} {b : β}
    (run : Path (p.bind k) es b) :
    ∃ a s t, Path p s a ∧ Path (k a) t b ∧ es = s ++ t := by
  induction p generalizing es with
  | ret a => exact ⟨a,[],es,.ret _,run,rfl⟩
  | fail => cases run
  | read f ih =>
    cases run with
    | read inner =>
      obtain ⟨a,s,t,h1,h2,rfl⟩ := ih _ inner
      exact ⟨a,_::s,t,.read h1,h2,rfl⟩
  | sample f ih =>
    cases run with
    | sample inner =>
      obtain ⟨a,s,t,h1,h2,rfl⟩ := ih _ inner
      exact ⟨a,_::s,t,.sample h1,h2,rfl⟩
  | grind n p ih =>
    cases run with
    | grind inner =>
      obtain ⟨a,s,t,h1,h2,rfl⟩ := ih inner
      exact ⟨a,_::s,t,.grind h1,h2,rfl⟩
  | commit h w p ih =>
    cases run with
    | commit inner =>
      obtain ⟨a,s,t,h1,h2,rfl⟩ := ih inner
      exact ⟨a,_::s,t,.commit h1,h2,rfl⟩
  | query i ps f ih =>
    cases run with
    | query inner =>
      obtain ⟨a,s,t,h1,h2,rfl⟩ := ih _ inner
      exact ⟨a,_::s,t,.query h1,h2,rfl⟩

theorem join_bind {p : Program F K α} {k : α → Program F K β} {s t : List (Event F K)}
    {a : α} {b : β} (hp : Path p s a) (hk : Path (k a) t b) : Path (p.bind k) (s ++ t) b := by
  induction hp with
  | ret => exact hk
  | read _ ih => exact .read (ih hk)
  | sample _ ih => exact .sample (ih hk)
  | grind _ ih => exact .grind (ih hk)
  | commit _ ih => exact .commit (ih hk)
  | query _ ih => exact .query (ih hk)

theorem returns_of {p : Program F K α} {es : List (Event F K)} {a : α}
    (run : Path p es a) (post : α → Prop) (ok : Program.Returns post p) : post a := by
  induction run with
  | ret => exact ok
  | read _ ih | sample _ ih | query _ ih => exact ih (ok _)
  | grind _ ih | commit _ ih => exact ih ok

end Path

section Shapes
variable {F K : Type} [Semiring F]

variable (act : Ops (Program F K) F)

omit [Semiring F] in
private theorem read_shape (n : Nat) : Program.Returns (fun xs => xs.length = n)
    (readScalars act n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Program.bind_returns (Program.returns_any _)
    intro x _
    apply Program.bind_returns ih
    intro xs len
    exact congrArg Nat.succ len

omit [Semiring F] in
private theorem sample_shape (n : Nat) : Program.Returns (fun xs => xs.length = n)
    (sampleChallenges act n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Program.bind_returns (Program.returns_any _)
    intro x _
    apply Program.bind_returns ih
    intro xs len
    exact congrArg Nat.succ len

private theorem sumcheck_shape (v : F) (count : Nat) (eqs : List (Option F)) :
    Program.Returns (fun z => z.1.length = eqs.length) (sumcheck act v count eqs) := by
  induction eqs generalizing v with
  | nil => rfl
  | cons e es ih =>
    apply Program.bind_returns (Program.returns_any _)
    intro msg _
    apply Program.bind_returns (Program.returns_any _)
    intro x _
    apply Program.bind_returns (ih _)
    intro z len
    exact congrArg Nat.succ len

private theorem layer_shape (h step : Nat) (c : KeccakClaim F) :
    Program.Returns (fun d => d.point.length = c.point.length) (verifyKeccakLayer act h step c) := by
  simp only [verifyKeccakLayer,Program.bind_eq]
  refine Program.bind_any _ _ _ ?_; intro product
  refine Program.bind_any _ _ _ ?_; intro check
  refine Program.bind_any _ _ _ ?_; intro grind
  refine Program.bind_any _ _ _ ?_; intro s
  refine Program.bind_returns (sumcheck_shape act _ _ _) ?_
  intro pv hp
  refine Program.bind_any _ _ _ ?_; intro localPV
  refine Program.bind_any _ _ _ ?_; intro triple
  refine Program.bind_any _ _ _ ?_; intro check2
  refine Program.bind_any _ _ _ ?_; intro grind2
  refine Program.bind_any _ _ _ ?_; intro beta
  exact hp.trans (List.length_map _)

private theorem layers_shape (h : Nat) (ss : List Nat) (c : KeccakClaim F) :
    Program.Returns (fun d => d.point.length = c.point.length) (keccakLayers act h ss c) := by
  induction ss generalizing c with
  | nil => rfl
  | cons step ss ih =>
    simp only [keccakLayers,Program.bind_eq]
    refine Program.bind_returns (layer_shape act h step c) ?_
    intro d hd
    have mono {α : Type} (p : Program F K α) (a b : α → Prop) (ha : Program.Returns a p)
        (imp : ∀ x, a x → b x) : Program.Returns b p := by
      induction p with
      | ret x => exact imp _ ha
      | fail => trivial
      | read k ih | sample k ih | query _ _ k ih => exact fun x => ih x (ha x)
      | grind _ k ih | commit _ _ k ih => exact ih ha
    exact mono _ _ _ (ih d) (fun _ hv => hv.trans hd)

private theorem open_shape (h : Nat) (c : KeccakClaim F) (first count : Nat) (value : F) :
    Program.Returns (fun z => z.1.length = qkeccakSlotBits)
      (keccakOpen act h c first count value) := by
  simp only [keccakOpen,Program.bind_eq]
  apply Program.bind_returns (sumcheck_shape act _ _ _)
  intro z len
  exact len.trans (by simp)

abbrev Column (F : Type) := Nat × List F × F

def openingShape (h : Nat) (inst : List F) (r : List (Column F) × List F × List F) : Prop :=
  (∃ (slot : List F) (word : F), slot.length = 6 ∧ r.1 = [(4,inst ++ slot,word)]) ∧
  r.2.1.length = h+6 ∧ r.2.2.length = 64

theorem verifier_shape (word : Nat → F) (h : Nat) (inst ys : List F)
    (len : inst.length = h) (floor : 4 ≤ h) :
    Program.Returns (openingShape h inst)
      (verifyKeccak (fun i p w => (i,p,w)) word act h inst ys) := by
  have two : 1 < keccakSegments := by decide
  simp only [verifyKeccak,ite_eq_left two,Program.bind_eq]
  refine Program.bind_any _ _ _ ?_; intro grind
  apply Program.bind_returns (sample_shape act _); intro segment hs
  apply Program.bind_returns (sample_shape act _); intro lanes hl
  refine Program.bind_any _ _ _ ?_; intro middle
  apply Program.bind_returns (layers_shape act _ _ _); intro c hc
  have seg : keccakSegmentBits = 1 := by decide
  have hc' : c.point.length = h - 4 + 1 := by
    simpa only [keccakFirstClaim,List.length_append,List.length_drop,len,hs,seg] using hc
  apply Program.bind_returns (pre := fun (cs : List (Column F)) =>
    ∃ (slot : List F) (v : F), slot.length = 6 ∧ cs = [(4,inst ++ slot,v)])
  · simp only [outputOpening,ite_eq_left two,Program.bind_eq]
    apply Program.bind_returns (open_shape act _ _ _ _ _); intro z hz
    refine Program.bind_any _ _ _ ?_; intro w
    refine Program.bind_any _ _ _ ?_; intro check
    exact ⟨z.1,w,hz,rfl⟩
  · intro cs hcs
    apply Program.bind_returns (sumcheck_shape act _ _ _); intro low hlow
    apply Program.bind_returns (open_shape act _ _ _ _ _); intro slot hslot
    apply Program.bind_returns (read_shape act _); intro slices hslices
    refine Program.bind_any _ _ _ ?_; intro check
    refine ⟨hcs,?_,hslices⟩
    simp only [List.length_append,List.length_take,hc',hlow,List.length_replicate,hslot]
    change 4 + min (h-4) (h-4+1) + 6 = h+6
    omega

variable [DecidableEq F]

private abbrev op := instructions F K

omit [Semiring F] in
private theorem reads_path (n : Nat) (es : List (Event F K)) (xs : List F)
    (ok : Path (readScalars (op (K := K)) n) es xs) :
    es = xs.map Event.read := by
  induction n generalizing es xs with
  | zero => cases ok; rfl
  | succ n ih =>
    obtain ⟨x,s,t,hx,hrest,rfl⟩ := Path.split_bind _ _ ok
    cases hx with
    | read inner =>
      cases inner
      obtain ⟨ys,s,t,hys,last,rfl⟩ := Path.split_bind _ _ hrest
      cases last
      simp only [List.append_nil,List.cons_append,List.nil_append,List.map_cons,ih s ys hys]

omit [Semiring F] in
/-- The extension-scalar reader consumes exactly the ordered messages it returns.
In particular the terminal slice opening consumes 64 reads with no intervening
challenge, proof of work, commitment or query. -/
theorem read_trace (n : Nat) (es : List (Event F K)) (xs : List F) :
    Path (readScalars (op (K := K)) n) es xs ↔ xs.length = n ∧ es = xs.map Event.read := by
  constructor
  · intro run
    exact ⟨Path.returns_of run _ (read_shape (instructions F K) n),reads_path n es xs run⟩
  · rintro ⟨rfl,rfl⟩
    induction xs with
    | nil => exact .ret _
    | cons x xs ih =>
      apply Path.read
      have append_ret {α β : Type} {p : Program F K α} {events : List (Event F K)} {a : α}
          (run : Path p events a) (f : α → β) :
          Path (p.bind (fun v => .ret (f v))) events (f a) := by
        induction run with
        | ret => exact .ret _
        | read _ ih => exact .read ih
        | sample _ ih => exact .sample ih
        | grind _ ih => exact .grind ih
        | commit _ ih => exact .commit ih
        | query _ ih => exact .query ih
      exact append_ret ih (List.cons x)

-- Verifier/Keccak.lean:209-214. The preceding sumchecks supply the scalar
-- multiplier, folded row of weights and target; the return point is already fixed.
def terminalOpening (scale : F) (weights : List F) (value : F) : Program F K (List F) := do
  let slices ← readScalars (op (K := K)) kBits
  (op (K := K)).equal (scale * dot weights slices) value
  return slices

/-- An exact acceptance criterion for the terminal slice opening, conditional
on the values supplied by the preceding sumchecks. It includes both directions:
every successful path satisfies the weighted equation, and every properly
ordered 64-scalar message satisfying the equation has a successful path. -/
theorem terminal_iff (scale : F) (weights : List F) (value : F)
    (es : List (Event F K)) (xs : List F) :
    Path (terminalOpening scale weights value) es xs ↔
      xs.length = 64 ∧ es = xs.map Event.read ∧ scale * dot weights xs = value := by
  simp only [terminalOpening,Program.bind_eq,Program.pure_eq]
  constructor
  · intro run
    obtain ⟨ys,s,t,hread,rest,rfl⟩ := Path.split_bind _ _ run
    obtain ⟨_,u,v,guard,returned,rfl⟩ := Path.split_bind _ _ rest
    cases returned
    obtain ⟨len,ev⟩ := (read_trace _ _ _).mp hread
    simp only [op,instructions] at guard
    split at guard
    · rename_i h
      cases guard
      exact ⟨len,by simpa using ev,h⟩
    · cases guard
  · rintro ⟨len,rfl,equation⟩
    have read := (read_trace (K := K) kBits (xs.map Event.read) xs).mpr ⟨len,rfl⟩
    have guard : Path ((op (K := K)).equal (scale * dot weights xs) value) [] () := by
      simp only [op,instructions,ite_eq_left equation]
      exact .ret _
    have rest := Path.join_bind (k := fun _ : Unit => Program.ret (K := K) (E := F) xs) guard (Path.ret xs)
    simpa only [List.append_nil] using Path.join_bind (k := fun ys =>
      ((op (K := K)).equal (scale * dot weights ys) value).bind (fun _ => .ret ys)) read rest

-- Executable tape semantics for the terminal opening. A scalar read is
-- represented by some x. All other event kinds map to none; the suffix is
-- returned untouched for the continuation of the enclosing verifier.
def decodeOpening (scale : F) (weights : List F) (value : F) (tape : List (Option F)) :
    Option (List F × List (Option F)) :=
  let messages := tape.take kBits
  let xs := messages.filterMap id
  if xs.length = kBits ∧ messages = xs.map some ∧ scale * dot weights xs = value then
    some (xs,tape.drop kBits)
  else none

/-- The native input-opening guard consumes exactly its 64 ordered scalar
messages, leaves the entire subsequent tape intact and enforces the folded row
equation with the multiplier produced by the instance sumcheck. -/
theorem decode_opening_iff (scale : F) (weights : List F) (value : F)
    (tape rest : List (Option F)) (xs : List F) :
    decodeOpening scale weights value tape = some (xs,rest) ↔
      xs.length = 64 ∧ tape = xs.map some ++ rest ∧ scale * dot weights xs = value := by
  constructor
  · intro h
    simp only [decodeOpening] at h
    split at h
    · rename_i ok
      obtain ⟨len,reads,eq⟩ := ok
      cases h
      exact ⟨len,by rw [← reads,List.take_append_drop],eq⟩
    · cases h
  · rintro ⟨len,rfl,eq⟩
    have width : (xs.map some).length = kBits := (List.length_map _).trans len
    simp only [decodeOpening,← width,List.take_left,List.drop_left,List.filterMap_map]
    simp [List.filterMap_some,len,kBits,eq]

private def Tail (last : α → List (Event F K)) (p : Program F K α) : Prop :=
  ∀ es r, Path p es r → ∃ front, es = front ++ last r

omit [Semiring F] [DecidableEq F] in
private theorem tail_bind (last : β → List (Event F K)) (p : Program F K α)
    (k : α → Program F K β) (after : ∀ a, Tail last (k a)) : Tail last (p.bind k) := by
  intro es r ok
  obtain ⟨a,s,t,_,hk,rfl⟩ := Path.split_bind p k ok
  obtain ⟨front,rfl⟩ := after a t r hk
  exact ⟨s++front,(List.append_assoc ..).symm⟩

private theorem verifier_tail (word : Nat → F) (h : Nat) (inst ys : List F) :
    Tail (fun (r : List (Column F) × List F × List F) => r.2.2.map (Event.read (K := K)))
      (verifyKeccak (fun i p w => (i,p,w)) word (op (K := K)) h inst ys) := by
  have two : 1 < keccakSegments := by decide
  simp only [verifyKeccak,ite_eq_left two,Program.bind_eq]
  with_reducible apply tail_bind; intro _
  with_reducible apply tail_bind; intro segment
  with_reducible apply tail_bind; intro lane
  with_reducible apply tail_bind; intro committed
  with_reducible apply tail_bind; intro claim
  with_reducible apply tail_bind; intro outputs
  with_reducible apply tail_bind; intro low
  with_reducible apply tail_bind; intro slot
  intro es r ok
  obtain ⟨slices,s,t,hread,hend,rfl⟩ := Path.split_bind _ _ ok
  obtain ⟨check,u,v,guard,returned,rfl⟩ := Path.split_bind _ _ hend
  cases returned
  simp only [instructions,op] at guard
  split at guard
  · cases guard
    exact ⟨[],by simpa using reads_path _ _ _ hread⟩
  · cases guard

/-- For every successful transcript of the full 12-layer, two-segment
reduction, identify the committed column and the terminal point dimensions.
The final 64 scalar reads, in order, are exactly the returned slice values. -/
theorem opening_trace (word : Nat → F) (h : Nat) (inst ys : List F)
    (es : List (Event F K)) (r : List (Column F) × List F × List F)
    (height : inst.length = h) (floor : 4 ≤ h)
    (accepted : Path (verifyKeccak (fun i p w => (i,p,w)) word (op (K := K)) h inst ys) es r) :
    openingShape h inst r ∧ ∃ front, es = front ++ r.2.2.map Event.read :=
  by
    constructor
    · with_reducible exact Path.returns_of (p := verifyKeccak (fun i p w => (i,p,w)) word (instructions F K) h inst ys) (es := es) (a := r) accepted (openingShape h inst) (verifier_shape (instructions F K) word h inst ys height floor)
    · have tail := verifier_tail (K := K) word h inst ys
      unfold Tail at tail
      exact tail es r accepted

end Shapes

end AnnexCTranscript
