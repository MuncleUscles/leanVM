import NativeSumcheck
import SubmittedPackRows

/-! Binding the stable prover's row folds to the pinned verifier at d3228718.
Every row starts at the native embedded post-linear bit planes. -/
namespace AnnexC.NativeProverTableSurvival
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front
open B_e3933f4c52bb99897314b41c8f98eb9fee3eb1ab3b0050ed48dedefd00960a55
open B_0e9eee224bb0e97c014be04d7f517877d8423855b4d47fa88f6b086c41268211.AnnexC
open B_beabb5b2edb4ea7ecb8855b07427d8493189b9d766d6eff582dd5d772b2c2285.AnnexC
open Finset

private theorem powers_eq (s a : E) (n : Nat) :
    PackingWeight.powersFrom a s n = powersFrom a s n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [PackingWeight.powersFrom,powersFrom,ih]

private theorem k_eq (s : E) :
    PackingWeight.scalarSum (PackingWeight.verifierWeights s) = kappaAt s := by
  have weights : PackingWeight.verifierWeights s = keccakInstanceWeights s := by
    unfold PackingWeight.verifierWeights keccakInstanceWeights powers
    rw [powers_eq]
    rfl
  rw [weights]
  exact kappa_eq s

private theorem weight (xs : List E) (i : Nat) : Kt.eqv xs i = eqAt xs i := by
  induction xs generalizing i with
  | nil => rw [Kt.eqv_nil,eqAt_nil]
  | cons a xs ih => rw [Kt.eqv_cons,eqAt_cons,ih]

theorem initial (T : States) (P : Nat) (s : E) (w old : List E) (len : old.length = P+1) :
    Kt.claimv (fun j => w.getD j 0) (kappaAt s) (Shat0 T P s) old =
      (Gpoly T P old w).eval s := by
  rw [Kt.claimv,len,eval_Gpoly]
  simp only [weight]
  rfl

private def lastRow (R : Nat → Nat → E) : List E → Nat → E
  | [] => R 0
  | x :: xs => lastRow (Kt.fold R x) xs

private theorem lastRow_eq (R : Nat → Nat → E) (xs : List E) (j : Nat) :
    lastRow R xs j = ∑ z ∈ range (2 ^ xs.length), eqAt xs z * R z j := by
  induction xs generalizing R with
  | nil => simp [lastRow]
  | cons x xs ih =>
    rw [lastRow,ih,List.length_cons,sum_cube_succ]
    apply Finset.sum_congr rfl
    intro z _
    rw [eqAt_cons,eqAt_cons]
    have h0 : 2*z % 2 = 0 := by omega
    have h1 : (2*z+1) % 2 = 1 := by omega
    have d0 : 2*z / 2 = z := by omega
    have d1 : (2*z+1) / 2 = z := by omega
    simp only [Kt.fold,Kt.line,Kt.fa,Kt.fm,h0,h1,d0,d1,ite_true,zero_ne_one,ite_false]
    ring

private theorem endpoint (T : States) (P : Nat) (s : E) (w xs : List E) (len : xs.length = P+1) :
    PackRows.normalized (fun j => w.getD j 0) (kappaAt s) (lastRow (Shat0 T P s) xs) =
      ∑ j ∈ range 1600, w.getD j 0 * (Shat T P s j xs / kappaAt s +
        (1+Shat T P s (keccakAlong j 1) xs / kappaAt s)* (Shat T P s (keccakAlong j 2) xs / kappaAt s)) := by
  simp only [PackRows.normalized,Shat,lastRow_eq,len]
  rfl

private theorem packet (v : E × E) (a c x : E) :
    PackRows.packetEval v a c x = polyEval (NativeSumcheck.message a c v) x := by
  simp [PackRows.packetEval,NativeSumcheck.message,polyEval,sumE]

private noncomputable def draw : Nat → (List E → ℚ) → ℚ
  | 0, f => f []
  | n+1, f => (∑ x : E, draw n (fun xs => f (x::xs))) / Fintype.card E

/-- The uniform rational tape average defining the submitted wire experiment. -/
noncomputable abbrev tapeAverage := draw

theorem tapeAverage_zero (f : List E → ℚ) : tapeAverage 0 f = f [] := rfl
theorem tapeAverage_succ (n : Nat) (f : List E → ℚ) : tapeAverage (n+1) f =
    (∑ x : E, tapeAverage n (fun xs => f (x::xs))) / Fintype.card E := rfl

private theorem congr_draw (n : Nat) (f g : List E → ℚ)
    (eq : ∀ xs, xs.length = n → f xs = g xs) : draw n f = draw n g := by
  induction n generalizing f g with
  | zero => exact eq [] rfl
  | succ n ih =>
    unfold draw
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact ih _ _ (fun xs len => eq (x::xs) (by simp [len]))

private theorem evaluation (S : NativeSumcheck.Strategy) (w : Nat → E) (k : E)
    (rs p : List E) (R : Nat → Nat → E) (c : E) :
    draw rs.length (fun xs =>
      if NativeSumcheck.finalValue S rs p c xs / k^2 = PackRows.normalized w k (lastRow R xs)
      then 1 else 0) = PackRows.play w k (fun past _ => S past) rs R p c := by
  induction rs generalizing R p c with
  | nil =>
    by_cases good : c / k^2 = PackRows.normalized w k (R 0) <;>
      simp [draw,PackRows.play,NativeSumcheck.finalValue,lastRow,good]
  | cons a rs ih =>
    simp only [List.length_cons,draw,PackRows.play,NativeSumcheck.finalValue,lastRow,packet]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact ih (p++[x]) (Kt.fold R x) (polyEval (NativeSumcheck.message a c (S p)) x)

noncomputable def normalizedAt (T : States) (P : Nat) (s : E) (w xs : List E) : E :=
  ∑ j ∈ range 1600, w.getD j 0 * (Shat T P s j xs / kappaAt s +
    (1+Shat T P s (keccakAlong j 1) xs / kappaAt s)*(Shat T P s (keccakAlong j 2) xs / kappaAt s))

open scoped Classical in
noncomputable def returned (T : States) (P : Nat) (s : E) (w old : List E)
    (S : NativeSumcheck.Strategy) (c : E) : ℚ := draw old.length fun xs =>
  if ∃ v : E, (sumcheck c 3 (old.map some)).after (NativeSumcheck.events S [] xs) = some (.ret (xs,v)) ∧
    v/(kappaAt s)^2 = normalizedAt T P s w xs then 1 else 0

/-- Transports the selected stable prover-table result to the original wire verifier and
its multilinear terminal row for the full P+1 pack/segment coordinates. -/
theorem verifier_pack_rounds (T : States) (P : Nat) (s : E) (w old : List E)
    (len : old.length = P+1) (S : NativeSumcheck.Strategy) (c : E) (bad : c ≠ (Gpoly T P old w).eval s) :
    returned T P s w old S c ≤ 1 - (1-2/(2 : ℚ)^128)^(P+1) := by
  classical
  have start : c ≠ Kt.claimv (fun j => w.getD j 0) (kappaAt s) (Shat0 T P s) old := by
    rwa [initial T P s w old len]
  have bound := PackRows.survival card_E s (fun j => w.getD j 0) (fun past _ => S past)
    old [] (Shat0 T P s) c
  simp only [k_eq,len] at bound
  apply le_trans (le_of_eq ?_) (bound start)
  rw [returned,← evaluation]
  apply congr_draw
  intro xs size
  rw [NativeSumcheck.native_return S old xs [] c size,endpoint T P s w xs (size.trans len)]
  simp [normalizedAt]

end AnnexC.NativeProverTableSurvival
