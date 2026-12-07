module

public import ChallengeEncoding
public import LeanVM.Protocol.Keccak.Words
public import LeanVM.Protocol.Keccak.Layer
public import LeanVM.Protocol.Field

/-! A circuit over the concrete KoalaBear quintic for the native product-polynomial
evaluation in an Annex C layer. Each native scalar has 128 signed Boolean wires.
Only fixed basis products enter the multiplication tensor. -/

@[expose] public section
namespace AnnexC.PackedEvaluation

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open Finset Wave3.PCS
open scoped ENNReal

abbrev Index := Fin 2 × Fin 64
abbrev Wires := Index → Challenge.Target

local instance : Fact (Irreducible koalabearQuinticPoly) := ⟨quintic_irreducible⟩

def coord (x : E) (i : Index) : Bool := (x.limb i.1).toBitVec.getLsbD i.2.val

def basis (i : Index) : E :=
  let e := ofK (K.ofBits (2 ^ i.2.val))
  if i.1 = 0 then e else e * y

private theorem base_expand (x : K) :
    (∑ j : Fin 64, if x.toBitVec.getLsbD j.val then ofK (K.ofBits (2 ^ j.val)) else 0) =
      ofK x := by
  have h := congrArg (algebraMap K E) (word_eq_sum x.toBitVec)
  rw [BF64.ofBitVec_toBitVec, map_sum, ← Fin.sum_univ_eq_sum_range] at h
  simpa only [show ofK = algebraMap K E from rfl, apply_ite, map_zero] using h.symm

private theorem expand (x : E) :
    (∑ i : Index, if coord x i then basis i else 0) = x := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [coord, basis, show ((1 : Fin 2) = 0) = False by decide, ↓reduceIte]
  have hi := congrArg (· * y) (base_expand (x.limb 1))
  rw [sum_mul] at hi
  simp only [ite_mul, zero_mul] at hi
  rw [base_expand, hi, ← E.eq_sum_limbs]

noncomputable def sign (b : Bool) : Challenge.Target := if b then -1 else 1

private theorem sign_injective : Function.Injective sign := by
  have h : (-1 : Challenge.Target) ≠ 1 := by
    intro he
    have eq : AdjoinRoot.of koalabearQuinticPoly (-1 : KoalaBear) =
        AdjoinRoot.of koalabearQuinticPoly 1 := by simpa only [map_neg, map_one] using he
    exact (by decide : (-1 : KoalaBear) ≠ 1) ((AdjoinRoot.of _).injective eq)
  intro a b hab
  cases a <;> cases b
  · rfl
  · exact False.elim (h hab.symm)
  · exact False.elim (h hab)
  · rfl

noncomputable def encode (x : E) : Wires := fun k => sign (coord x k)

theorem encode_injective : Function.Injective encode := by
  intro x z h
  have he (i : Index) : coord x i = coord z i := sign_injective (congrFun h i)
  calc x = ∑ i : Index, if coord x i then basis i else 0 := (expand x).symm
       _ = ∑ i : Index, if coord z i then basis i else 0 := by simp only [he]
       _ = z := expand z

noncomputable def decodeLimb (w : Wires) (l : Fin 2) : K := by
  classical
  exact BF64.ofBitVec ((BitVec.ofBoolListLE (List.ofFn fun j : Fin 64 =>
    decide (w (l, j) = -1))).cast List.length_ofFn)

/-- Reconstruct the native word by reading the two limbs least-significant bit first. -/
noncomputable def decode (w : Wires) : E := E.ofLimbs (decodeLimb w 0) (decodeLimb w 1)

def canonical (w : Wires) : Prop := ∀ k, w k * w k = 1

private theorem encode_decode {w : Wires} (ok : canonical w) : encode (decode w) = w := by
  classical
  funext k
  obtain ⟨l, j⟩ := k
  have hl : (decode w).limb l = decodeLimb w l := by fin_cases l <;> rfl
  simp only [encode, coord, hl, decodeLimb, BF64.toBitVec_ofBitVec,
    BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn, j.isLt, dite_eq_left, Option.getD_some]
  have different : (1 : Challenge.Target) ≠ -1 := fun h =>
    (by decide : false ≠ true) (sign_injective (show sign false = sign true from h))
  rcases mul_self_eq_one_iff.mp (ok (l,j)) with h | h <;> simp [h, different, sign]

/-- The quadratic Boolean constraints characterize the native 128-bit word image,
including uniqueness of its native preimage. -/
theorem canonical_iff (w : Wires) : canonical w ↔ ∃! x, encode x = w := by
  constructor
  · intro h
    exact ⟨decode w, encode_decode h, fun x hx => encode_injective (hx.trans (encode_decode h).symm)⟩
  · rintro ⟨x, rfl, _⟩ k
    unfold encode
    cases coord x k <;> simp [sign]

theorem decode_encode (x : E) : decode (encode x) = x := by
  have valid : canonical (encode x) := (canonical_iff _).2
    ⟨x, rfl, fun _ h => encode_injective h⟩
  exact encode_injective (encode_decode valid)

private theorem encode_zero (k : Index) : encode 0 k = 1 := by
  simp [encode, coord, limb_zero, sign]

private theorem encode_add (x z : E) (k : Index) :
    encode (x + z) k = encode x k * encode z k := by
  simp only [encode, coord, limb_add, toBitVec_add, BitVec.getLsbD_xor]
  cases (x.limb k.1).toBitVec.getLsbD k.2.val <;>
    cases (z.limb k.1).toBitVec.getLsbD k.2.val <;> simp [sign]

private theorem encode_sum {ι : Type} (s : Finset ι) (f : ι → E) (k : Index) :
    encode (∑ i ∈ s, f i) k = ∏ i ∈ s, encode (f i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [encode_zero]
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, encode_add, ih]

/-- In the signed encoding, false is 1 and true is -1. This polynomial is AND. -/
noncomputable def andGate (a b : Challenge.Target) : Challenge.Target :=
  1 - AdjoinRoot.of koalabearQuinticPoly (1065353217 : KoalaBear) * (1 - a) * (1 - b)

private theorem and_sign (a b : Bool) : andGate (sign a) (sign b) = sign (a && b) := by
  have half : (2 : Challenge.Target) * AdjoinRoot.of koalabearQuinticPoly (1065353217 : KoalaBear) = 1 := by
    simpa only [map_mul, map_one, map_ofNat] using congrArg (AdjoinRoot.of koalabearQuinticPoly)
      (by decide : (2 : KoalaBear) * 1065353217 = 1)
  cases a <;> cases b <;> simp [andGate, sign]
  linear_combination -2 * half

/-- Native scalar addition uses one field multiplication per signed wire. -/
noncomputable def addWords (a b : Wires) : Wires := fun k => a k * b k

theorem add_correct (x z : E) : addWords (encode x) (encode z) = encode (x + z) :=
  funext fun k => (encode_add x z k).symm

/-- The only binary-field operations below compute fixed, public basis constants.
The operands are target-field wires throughout the circuit. -/
noncomputable def mulWords (a b : Wires) : Wires := fun k =>
  ∏ i : Index, ∏ j : Index,
    if coord (basis i * basis j) k then andGate (a i) (b j) else 1

theorem mul_correct (x z : E) : mulWords (encode x) (encode z) = encode (x * z) := by
  funext k
  have prod : x * z = ∑ i : Index, ∑ j : Index,
      (if coord x i then basis i else 0) * (if coord z j then basis j else 0) := by
    simp only [← mul_sum, ← sum_mul, expand]
  rw [prod, encode_sum]
  unfold mulWords
  apply prod_congr rfl
  intro i _
  rw [encode_sum]
  apply prod_congr rfl
  intro j _
  simp only [encode, and_sign]
  have zeroCoord : coord 0 k = false := by simp [coord, limb_zero]
  cases coord x i <;> cases coord z j <;> cases h : coord (basis i * basis j) k <;>
    simp [h, sign, zeroCoord]

/-- Evaluate the actual constant-first Horner schedule on the target-field wires. -/
noncomputable def horner (coefficients : List Wires) (point : Wires) : Wires :=
  coefficients.foldr (fun c acc => addWords (mulWords acc point) c) (fun _ => 1)

theorem horner_correct (coefficients : List E) (point : E) :
    horner (coefficients.map encode) (encode point) = encode (polyEval coefficients point) := by
  induction coefficients with
  | nil => exact funext fun k => (encode_zero k).symm
  | cons c cs ih =>
    change addWords (mulWords (horner (cs.map encode) (encode point)) (encode point)) (encode c) =
      encode (polyEval cs point * point + c)
    rw [ih, mul_correct]
    exact funext fun k => (encode_add _ _ k).symm

/-- For the committed packed polynomial of a real layer, a fixed inconsistent
47-word message has the same evaluation escape bound on the signed wires. The
average uses the uniform *native* challenge, encoded wire by wire. -/
theorem packed_evaluation_escape (T : States) (P : Nat) (point weights product : List E)
    (hlen : product.length = productBits)
    (different : ¬ ∀ c < 47, product.getD c 0 = (Gpoly T P point weights).coeff c) :
    avgE (fun s => indE (horner (product.map encode) (encode s) =
      horner ((gList (Gpoly T P point weights)).map encode) (encode s))) ≤ 46 / (2 ^ 128 : ℝ≥0∞) := by
  have degree := natDegree_Gpoly T P point weights
  simp only [horner_correct, encode_injective.eq_iff, polyEval_gList degree]
  simpa only [errE, card_E, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv] using
    (s_escape (G := Gpoly T P point weights) hlen degree different)

theorem canonical_horner (product : List Wires) (valid : ∀ w ∈ product, canonical w) (s : E) :
    horner product (encode s) = encode (polyEval (product.map decode) s) := by
  have h : (product.map decode).map encode = product := by
    rw [List.map_map]
    calc product.map (encode ∘ decode) = product.map id :=
           List.map_congr_left (fun w hw => encode_decode (valid w hw))
         _ = product := List.map_id product
  simpa only [h] using horner_correct (product.map decode) s

/-- The same bound for any fixed coefficient wires satisfying the field constraints. -/
theorem constrained_packed_escape (T : States) (P : Nat) (point weights : List E)
    (product : List Wires) (hlen : product.length = productBits)
    (valid : ∀ w ∈ product, canonical w)
    (different : ¬ ∀ c < 47, (product.map decode).getD c 0 = (Gpoly T P point weights).coeff c) :
    avgE (fun s => indE (horner product (encode s) =
      horner ((gList (Gpoly T P point weights)).map encode) (encode s))) ≤ 46 / (2 ^ 128 : ℝ≥0∞) := by
  have bound := packed_evaluation_escape T P point weights (product.map decode)
    (by simpa only [List.length_map] using hlen) different
  simpa only [canonical_horner product valid, horner_correct] using bound

end AnnexC.PackedEvaluation
