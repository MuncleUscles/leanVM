module

public import LeanVM.Protocol.Compile.Prover
public import LeanVM.Protocol.Keccak.Layer

/-! Expected payoff for the original interactive verifier program. Only a
sample node averages fresh randomness. Scalar and commitment choices use
upstream's history-dependent strategy; rejected paths contribute zero. -/

@[expose] public section
namespace AnnexC.Interactive

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open scoped ENNReal

abbrev Sampler := List Ev → (E → ℝ≥0∞) → ℝ≥0∞

noncomputable def evaluate {α : Type} (sample : Sampler) (S : Strategy)
    (pay : α → List Ev → ℝ≥0∞) : VerifierProgram α → List Ev → ℝ≥0∞
  | .ret a, h => pay a h
  | .fail, _ => 0
  | .read k, h => evaluate sample S pay (k (S.msg h)) (h ++ [.read (S.msg h)])
  | .sample k, h => sample h fun x => evaluate sample S pay (k x) (h ++ [.sample x])
  | .grind n k, h => evaluate sample S pay k (h ++ [.grind n])
  | .commit ht w k, h => evaluate sample S pay k (h ++ [.commit ht w (S.word h)])
  | .query i ps k, h => match answer h i ps with
    | none => 0
    | some rows => evaluate sample S pay (k rows) (h ++ [.query rows])

noncomputable abbrev expect {α : Type} (S : Strategy) (p : VerifierProgram α) (h : List Ev)
    (pay : α → List Ev → ℝ≥0∞) := evaluate (fun _ => avgE) S pay p h

/-- Point sampling recovers the upstream interactive interpreter for every
program and history, including rejection. -/
theorem deterministic_evaluate {α : Type} (S : Strategy) (ch : List Ev → E) (pay : α → ℝ≥0∞)
    (p : VerifierProgram α) (h : List Ev) :
    evaluate (fun hist f => f (ch hist)) S (fun a _ => pay a) p h =
      ((S.runFrom ch p h).map pay).getD 0 := by
  induction p generalizing h with
  | ret | fail => rfl
  | read k ih => exact ih _ _
  | sample k ih => exact ih _ _
  | grind n k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [evaluate, Strategy.runFrom]
    cases answer h i ps <;> simp only [Option.map_none, Option.getD_none]
    exact ih _ _

theorem expect_bind {α β : Type} (S : Strategy) (p : VerifierProgram α) (f : α → VerifierProgram β)
    (h : List Ev) (pay : β → List Ev → ℝ≥0∞) :
    expect S (p.bind f) h pay = expect S p h (fun a h' => expect S (f a) h' pay) := by
  induction p generalizing h with
  | ret | fail => rfl
  | read k ih => exact ih _ _
  | sample k ih => exact congrArg avgE (funext fun x => ih x _)
  | grind n k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [VerifierProgram.bind, expect, evaluate]
    split <;> first | rfl | exact ih _ _

theorem expect_zero {α : Type} (S : Strategy) (p : VerifierProgram α) (h : List Ev) :
    expect S p h (fun _ _ => 0) = 0 := by
  induction p generalizing h with
  | ret | fail => rfl
  | read k ih => exact ih _ _
  | grind n k ih => exact ih _
  | commit ht w k ih => exact ih _
  | sample k ih => exact le_antisymm (avgE_le_of_le fun x => (ih x _).le) zero_le
  | query i ps k ih =>
    simp only [expect, evaluate]
    split <;> first | rfl | exact ih _ _

/-- A bound of n/|E| on transitions from a false initial relation to a true
final one. Shape is guaranteed on every returned value. A bounded continuation
may use the entire resulting history. -/
def Budget {α : Type} (p : VerifierProgram α) (initial : Prop)
    (shape valid : α → Prop) (n : Nat) : Prop :=
  ∀ (S : Strategy) (h : List Ev) (pay : α → List Ev → ℝ≥0∞) (b cap : ℝ≥0∞), cap ≤ 1 →
    (∀ a h', shape a → pay a h' ≤ cap ∧ (¬valid a → pay a h' ≤ b)) →
    expect S p h pay ≤ cap ∧ (¬initial → expect S p h pay ≤ errE n + b)

theorem err_add (n m : Nat) : errE (n + m) = errE n + errE m := by
  simp [errE, add_mul]

theorem Budget.bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {A : Prop} {shape valid : α → Prop} {out good : β → Prop} {n m : Nat}
    (first : Budget p A shape valid n)
    (rest : ∀ a, shape a → Budget (f a) (valid a) out good m) :
    Budget (p.bind f) A out good (n + m) := by
  intro S h pay b cap hcap limit
  rw [expect_bind]
  have bound := first S h (fun a h' => expect S (f a) h' pay) (errE m + b) cap hcap
    (fun a h' ha => rest a ha S h' pay b cap hcap limit)
  exact ⟨bound.1, fun hbad => by simpa only [err_add, add_assoc] using bound.2 hbad⟩

theorem Budget.change {α : Type} {p : VerifierProgram α} {A A' : Prop}
    {shape valid shape' valid' : α → Prop} {n : Nat} (rule : Budget p A shape valid n)
    (pre : A → A') (sh : ∀ a, shape a → shape' a) (post : ∀ a, shape a → valid' a → valid a) :
    Budget p A' shape' valid' n := by
  intro S h pay b cap hcap limit
  have res := rule S h pay b cap hcap (fun a h' hs =>
    let hb := limit a h' (sh a hs)
    ⟨hb.1, fun bad => hb.2 (fun good => bad (post a hs good))⟩)
  exact ⟨res.1, fun bad => res.2 fun good => bad (pre good)⟩

/-- Carry an already fixed proposition through another part of the verifier. -/
theorem Budget.carry {α : Type} {p : VerifierProgram α} {A : Prop} {shape valid : α → Prop}
    {n : Nat} (rule : Budget p A shape valid n) (R : Prop) :
    Budget p (A ∧ R) shape (fun a => valid a ∧ R) n := by
  by_cases hr : R
  · simpa only [hr, and_true] using rule
  · intro S h pay b cap hcap limit
    have bound := rule S h pay b (min cap b) ((min_le_left _ _).trans hcap) (by
      intro a h' hs
      have res := limit a h' hs
      have low := res.2 (fun good => hr good.2)
      exact ⟨le_min res.1 low, fun _ => low⟩)
    exact ⟨bound.1.trans (min_le_left _ _), fun _ =>
      (bound.1.trans (min_le_right _ _)).trans le_add_self⟩

theorem budget_ret {α : Type} (a : α) {A : Prop} (shape valid : α → Prop)
    (hs : shape a) (hv : valid a → A) : Budget (.ret a) A shape valid 0 := by
  intro S h pay b cap hcap limit
  exact ⟨(limit a h hs).1, fun bad => by
    simpa [expect, evaluate, errE] using (limit a h hs).2 (fun good => bad (hv good))⟩

theorem budget_require (cond : Prop) [Decidable cond] {A B : Prop} (imp : cond → B → A) :
    Budget (VerifierProgram.require cond) A (fun _ => cond) (fun _ => B) 0 := by
  by_cases hc : cond
  · simpa only [VerifierProgram.require, ite_eq_left hc] using
      budget_ret () (fun _ => cond) (fun _ => B) hc (imp hc)
  · simp only [VerifierProgram.require, ite_eq_right hc]
    intro S h pay b cap hcap limit
    exact ⟨zero_le, fun _ => zero_le⟩

theorem budget_grind (bits : Nat) (A : Prop) :
    Budget (VerifierProgram.grindProofOfWork bits) A (fun _ => True) (fun _ => A) 0 := by
  intro S h pay b cap hcap limit
  unfold VerifierProgram.grindProofOfWork
  split <;> exact ⟨(limit () _ trivial).1, fun bad => by
    simpa only [errE, Nat.cast_zero, zero_mul, zero_add, expect, evaluate] using
      (limit () _ trivial).2 bad⟩

theorem budget_read (A : Prop) :
    Budget VerifierProgram.readScalar A (fun _ => True) (fun _ => A) 0 := by
  intro S h pay b cap hcap limit
  exact ⟨(limit _ _ trivial).1, fun bad => by
    simpa [expect, VerifierProgram.readScalar, evaluate, errE] using (limit _ _ trivial).2 bad⟩

theorem budget_readN (A : Prop) : ∀ n,
    Budget (VerifierProgram.readScalars n) A (fun xs => xs.length = n) (fun _ => A) 0
  | 0 => budget_ret [] _ _ rfl id
  | n+1 => (budget_read A).bind fun x _ =>
      (budget_readN A n).bind fun xs hx =>
        budget_ret (x :: xs) _ _ (by simp [hx]) id

theorem budget_sample {A : Prop} (valid : E → Prop) (n : Nat)
    (escape : ¬A → avgE (fun x => indE (valid x)) ≤ errE n) :
    Budget VerifierProgram.sampleChallenge A (fun _ => True) valid n := by
  intro S h pay b cap hcap limit
  change avgE (fun x => pay x (h ++ [.sample x])) ≤ cap ∧ _
  refine ⟨avgE_le_of_le fun x => (limit x _ trivial).1, ?_⟩
  intro bad
  calc
    _ ≤ avgE (fun x => indE (valid x) + b) := by
      apply avgE_mono
      intro x
      by_cases good : valid x
      · rw [indE_of good]; exact ((limit x _ trivial).1.trans hcap).trans le_self_add
      · rw [indE_of_not good, zero_add]; exact (limit x _ trivial).2 good
    _ ≤ avgE (fun x => indE (valid x)) + b := by
      have hb := avgE_le_of_le (f := fun _ => b) (c := b) fun _ => le_rfl
      unfold avgE at hb ⊢
      rw [Finset.sum_add_distrib, mul_add]
      exact add_le_add le_rfl hb
    _ ≤ _ := add_le_add (escape bad) le_rfl

theorem Budget.probability {α : Type} {p : VerifierProgram α} {A : Prop} {shape valid : α → Prop}
    {n : Nat} (rule : Budget p A shape valid n) (S : Strategy) (h : List Ev) (bad : ¬A) :
    expect S p h (fun a _ => indE (valid a)) ≤ errE n := by
  have bound := rule S h (fun a _ => indE (valid a)) 0 1 le_rfl
    (fun a _ _ => ⟨indE_le_one _, fun hv => (indE_of_not hv).le⟩)
  simpa only [add_zero] using bound.2 bad

end AnnexC.Interactive
