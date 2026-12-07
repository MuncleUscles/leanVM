module

public import LeanVM.Protocol.Keccak.LayerSum
public import LeanVM.Protocol.Compile.SpecRules.Basic
public import LeanVM.Protocol.Field
public import PackedEvaluation

/-! Interactive agreement at the pinned pack-and-segment sumcheck.
The equality weights belong to the incoming claim. The two coefficients
of each wire message may depend on the entire previous challenge history. -/

@[expose] public section
namespace AnnexC.NativeSumcheck

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open Polynomial Finset
open scoped ENNReal

namespace Credited
-- Exact round declaration from Keccak PR 159, Git blob df134a8e5f4a8ea7bb4c87540e325ce7f8342df3.
def round {F : Type*} [Field F] [DecidableEq F] (d : ℕ) (m : List F → Polynomial F)
 (past : List F) (c r : F) : Bool :=
 Nat.ble (m past).natDegree d &&
 ((m past).eval 0 + r * ((m past).eval 1 - (m past).eval 0) == c)
end Credited

/-- In the credited predicate, acceptance on every fresh challenge forces
both endpoint values to equal the incoming claim. -/
theorem all_challenges_iff {F : Type*} [Field F] [DecidableEq F] (d : Nat)
    (m : List F → Polynomial F) (past : List F) (c : F) :
    (∀ x, Credited.round d m past c x = true) ↔
      (m past).natDegree ≤ d ∧ (m past).eval 0 = c ∧ (m past).eval 1 = c := by
  simp only [Credited.round, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
  constructor
  · intro h
    refine ⟨(h 0).1, by simpa using (h 0).2, ?_⟩
    simpa using (h 1).2
  · rintro ⟨hd,h0,h1⟩ x
    simp [hd, h0, h1]

abbrev Strategy := List E → E × E

/-- Reconstructed coefficient list in equality mode. The packet supplies
the linear and quadratic coefficients, in this order. -/
def message (weight claim : E) (packet : E × E) : List E :=
  [claim + weight * sumE [packet.1, packet.2], packet.1, packet.2]

/-- The native events for a sequence of challenges, with no grind at degree three. -/
def events (S : Strategy) : List E → List E → List Ev
  | _, [] => []
  | past, x :: xs =>
    let b := S past
    .read b.1 :: .read b.2 :: .sample x :: events S (past ++ [x]) xs

def finalValue (S : Strategy) : List E → List E → E → List E → E
  | a :: as, past, c, x :: xs =>
    finalValue S as (past ++ [x]) (polyEval (message a c (S past)) x) xs
  | _, _, c, _ => c

/-- The transcript interpretation above runs the actual verifier program to a
return. This includes both coefficient reads, derivation of the missing coefficient,
the zero-bit grind, and the subsequent fresh sample in every round. -/
theorem native_return (S : Strategy) : ∀ (weights tape past : List E) (c : E),
    tape.length = weights.length →
    (sumcheck c 3 (weights.map some)).after (events S past tape) =
      some (.ret (tape, finalValue S weights past c tape))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: as, x :: xs, past, c, h => by
    let b := S past
    let next := polyEval (message a c b) x
    let prepend := fun res : List E × E => VerifierProgram.ret (x :: res.1, res.2)
    change ((sumcheck next 3 (as.map some)).bind prepend).after (events S (past ++ [x]) xs) = _
    have ih := native_return S as xs (past ++ [x]) next (by simpa using h)
    exact VerifierProgram.after_bind_of_after prepend _ _ ih

/-- X is a valid honest normalized round for every incoming equality weight.
The program returns the independently sampled x. At that same pair of values,
the credited acceptance predicate applied to X holds exactly when x = weight. -/
theorem honest_linear_round (a x : E) :
    (sumcheck a 3 [some a]).after [.read 1, .read 0, .sample x] = some (.ret ([x], x)) ∧
      (Credited.round 2 (fun _ : List E => X) [] a x = true ↔ x = a) := by
  constructor
  · have h := native_return (fun _ => (1, 0)) [a] [x] [] a rfl
    have aa : a + a = 0 := CharTwo.add_self_eq_zero a
    simpa only [List.map_cons, List.map_nil, events, finalValue, message, sumE, List.foldl_cons, List.foldl_nil,
      zero_add, add_zero, mul_one, aa, polyEval, List.foldr_cons, List.foldr_nil, zero_mul,
      one_mul] using h
  · simp [Credited.round]

/-- Average over exactly n fresh, independent uniform native samples. -/
noncomputable def tapes : Nat → (List E → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f []
  | n+1, f => avgE fun x => tapes n (fun xs => f (x :: xs))

private theorem tapes_one (n : Nat) (f : List E → ℝ≥0∞) (hf : ∀ xs, f xs ≤ 1) :
    tapes n f ≤ 1 := by
  induction n generalizing f with
  | zero => exact hf []
  | succ n ih => exact avgE_le_one fun x => ih _ fun xs => hf (x :: xs)

private theorem tapes_congr (n : Nat) {f g : List E → ℝ≥0∞}
    (h : ∀ xs, xs.length = n → f xs = g xs) : tapes n f = tapes n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    unfold tapes
    congr 1
    exact funext fun x => ih (fun xs hlen => h (x :: xs) (by simp [hlen]))

private theorem avg_add_const (f : E → ℝ≥0∞) (b : ℝ≥0∞) :
    avgE (fun x => f x + b) ≤ avgE f + b := by
  have hc := avgE_le_of_le (f := fun _ => b) (c := b) fun _ => le_rfl
  unfold avgE at hc ⊢
  rw [sum_add_distrib, mul_add]
  exact add_le_add le_rfl hc

private theorem round_escape (S : Strategy) (F : List E → E) (old past : List E)
    (family : EqFamily (fun (_ : Unit) => F) old 2) {a c : E} (hlt : past.length < old.length)
    (ha : a = old[past.length]) (hc : c ≠ F past) :
    avgE (fun x => indE (polyEval (message a c (S past)) x = F (past ++ [x]))) ≤ errE 2 := by
  let m := message a c (S past)
  have split : RoundSplit (some a) c (polyEval m 0) (polyEval m 1) :=
    split_some a c [(S past).1, (S past).2]
  have neq : ¬ ∀ x, polyEval m x = F (past ++ [x]) := by
    intro same
    apply hc
    unfold RoundSplit at split
    rw [same, same, ha] at split
    exact split.symm.trans (family () past hlt).2.symm
  have bound := msg_escape (msg := m) (d := 2) (by simp [m, message])
    (family () past hlt).1 neq (fun _ => 1) (PolyLE.const 0 1) ⟨0, one_ne_zero⟩
  simpa only [one_mul, Nat.add_zero] using bound

private theorem adaptive_bound (S : Strategy) (F : List E → E) (old : List E)
    (family : EqFamily (fun (_ : Unit) => F) old 2) :
    ∀ (weights past : List E) (c : E), weights = old.drop past.length → c ≠ F past →
    tapes weights.length (fun xs => indE (finalValue S weights past c xs = F (past ++ xs))) ≤
      errE (2 * weights.length)
  | [], past, c, _, wrong => by simp [tapes, finalValue, indE_of_not wrong, errE]
  | a :: as, past, c, remaining, wrong => by
    have hlt : past.length < old.length := by
      by_contra! h
      rw [List.drop_eq_nil_of_le h] at remaining
      exact List.cons_ne_nil _ _ remaining
    have ha : a = old[past.length] := by
      have h := congrArg List.head? remaining
      simpa only [List.head?_cons, List.head?_drop, List.getElem?_eq_getElem hlt, Option.some.injEq] using h
    let next := fun x => polyEval (message a c (S past)) x
    let agrees := fun x => next x = F (past ++ [x])
    have hstep := round_escape S F old past family hlt ha wrong
    change avgE (fun x => tapes as.length (fun xs =>
      indE (finalValue S as (past ++ [x]) (next x) xs = F (past ++ x :: xs)))) ≤ _
    calc
      _ ≤ avgE (fun x => indE (agrees x) + errE (2 * as.length)) := by
        apply avgE_mono
        intro x
        by_cases hit : agrees x
        · rw [indE_of hit]
          exact (tapes_one _ _ fun _ => indE_le_one _).trans le_self_add
        · rw [indE_of_not hit, zero_add]
          have tail : as = old.drop (past ++ [x]).length := by
            rw [List.length_append, List.length_singleton, ← List.drop_drop, ← remaining]
            rfl
          simpa only [List.append_assoc, List.singleton_append] using
            adaptive_bound S F old family as (past ++ [x]) (next x) tail hit
      _ ≤ avgE (fun x => indE (agrees x)) + errE (2 * as.length) := avg_add_const _ _
      _ ≤ errE 2 + errE (2 * as.length) := add_le_add hstep le_rfl
      _ = errE (2 * (a :: as).length) := by simp only [List.length_cons, errE]; push_cast; ring

/-- Probability of the actual pack-and-segment verifier returning the honest FP
value from a different initial claim, for any adaptive coefficient strategy. -/
theorem native_pack_soundness (S : Strategy) (T : States) (P : Nat) (s : E)
    (w r : List E) (hr : r.length = P+1) (c : E) (wrong : c ≠ (Gpoly T P r w).eval s) :
    tapes r.length (fun xs => indE ((sumcheck c 3 (r.map some)).after (events S [] xs) =
      some (.ret (xs, FP T P s w r xs)))) ≤ (2 * (P+1 : Nat) : ℝ≥0∞) / 2^128 := by
  have family := FP_eqFamily P s w (fun _ : Unit => T) r hr
  have bound := adaptive_bound S (FP T P s w r) r family r [] c rfl (by simpa only [FP_nil] using wrong)
  have identical := tapes_congr r.length (f := fun xs => indE
      ((sumcheck c 3 (r.map some)).after (events S [] xs) = some (.ret (xs, FP T P s w r xs))))
    (g := fun xs => indE (finalValue S r [] c xs = FP T P s w r ([] ++ xs))) (by
      intro xs hx
      rw [native_return S r xs [] c hx]
      simp)
  rw [identical]
  simpa only [errE, card_E, hr, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, div_eq_mul_inv] using bound

open PackedEvaluation

/-- Starting with the constrained 47-word packet, carry its decoded signed-wire
Horner result through every native pack and segment round. The run can depend on
the initial packing challenge as well as all previous sumcheck samples. -/
theorem packed_through_sumcheck (S : E → Strategy) (T : States) (P : Nat) (w r : List E)
    (hr : r.length = P+1) (product : List Wires) (hlen : product.length = productBits)
    (valid : ∀ z ∈ product, canonical z)
    (different : ¬ ∀ i < 47, (product.map decode).getD i 0 = (Gpoly T P r w).coeff i) :
    avgE (fun s => tapes r.length (fun xs => indE
      ((sumcheck (decode (horner product (encode s))) 3 (r.map some)).after (events (S s) [] xs) =
        some (.ret (xs, FP T P s w r xs))))) ≤ (46 + 2 * (P+1 : Nat) : ℝ≥0∞) / 2^128 := by
  let c := fun s => polyEval (product.map decode) s
  let honest := fun s => (Gpoly T P r w).eval s
  let budget : ℝ≥0∞ := (2 * (P+1 : Nat) : ℝ≥0∞) / 2^128
  have first := constrained_packed_escape T P r w product hlen valid different
  simp only [canonical_horner product valid, horner_correct, encode_injective.eq_iff,
    polyEval_gList (natDegree_Gpoly T P r w)] at first
  simp only [canonical_horner product valid, decode_encode]
  calc
    _ ≤ avgE (fun s => indE (c s = honest s) + budget) := by
      apply avgE_mono
      intro s
      by_cases good : c s = honest s
      · rw [indE_of good]
        exact (tapes_one _ _ fun _ => indE_le_one _).trans le_self_add
      · rw [indE_of_not good, zero_add]
        exact native_pack_soundness (S s) T P s w r hr (c s) good
    _ ≤ avgE (fun s => indE (c s = honest s)) + budget := avg_add_const _ _
    _ ≤ 46 / (2^128 : ℝ≥0∞) + budget := add_le_add first le_rfl
    _ = _ := by simp only [budget, div_eq_mul_inv, add_mul]

end AnnexC.NativeSumcheck
