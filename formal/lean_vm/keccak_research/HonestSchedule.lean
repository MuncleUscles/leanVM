import Credited159
import CreditedTail

/-! Exact honest-message premise of the credited schedule theorem (#159), and
its interpretation for the genuine post-skip prover rows transcribed in #166.
In #159 the same sample both checks a weighted Boolean sum and evaluates the
polynomial. In pinned Bus.lean:35–52 the weight precedes the fresh sample. -/
namespace AnnexC.HonestSchedule
open Polynomial
open B_e3933f4c52bb99897314b41c8f98eb9fee3eb1ab3b0050ed48dedefd00960a55
open B_53e15cf089540f8185c55e2de656ab08973b0641459bd2f5874e54a10322c1c8

variable {F : Type} [Field F] [DecidableEq F]

/-- At every prefix of the schedule, both Boolean endpoints equal the current
claim, and this holds recursively for all subsequent fresh samples. -/
def endpoints : List Nat → List (List F → F[X]) → List F → F → Prop
  | [], _, _, _ => True
  | _::_, [], _, _ => False
  | d::ds, m::ms, past, c =>
      (m past).natDegree ≤ d ∧ (m past).eval 0 = c ∧ (m past).eval 1 = c ∧
        ∀ x : F, endpoints ds ms (x::past) ((m past).eval x)

private abbrev StepMessage (F : Type) [Field F] := (Nat × (List F → F[X])) × F

private def advance (s : List F × F × Bool) (t : StepMessage F) : List F × F × Bool :=
  (t.2::s.1, (t.1.2 s.1).eval t.2, s.2.2 && Contribution.round t.1.1 t.1.2 s.1 s.2.1 t.2)

private theorem rejected (ts : List (StepMessage F)) (p : List F) (c : F) :
    (ts.foldl advance (p,c,false)).2.2 = false := by
  induction ts generalizing p c with
  | nil => rfl
  | cons t ts ih => exact ih _ _

private theorem pass_cons (d : Nat) (ds : List Nat) (m : List F → F[X]) (ms : List (List F → F[X]))
    (p : List F) (c x : F) (xs : List F) :
    Contribution.passAll (d::ds) (m::ms) p c (x::xs) =
      (Contribution.round d m p c x && Contribution.passAll ds ms (x::p) ((m p).eval x) xs) := by
  unfold Contribution.passAll
  simp only [List.length_cons,List.zip_cons_cons,List.foldl_cons,Nat.succ_le_succ_iff]
  generalize hs : Contribution.round d m p c x = b
  cases b with
  | true => simp
  | false =>
    simp only [Bool.true_and,Bool.false_and]
    change (_ && _ && (List.foldl advance (x::p,(m p).eval x,false) _).2.2) = false
    rw [rejected,Bool.and_false]

private theorem round_all (d : Nat) (m : List F → F[X]) (p : List F) (c : F) :
    (∀ x, Contribution.round d m p c x = true) ↔
      (m p).natDegree ≤ d ∧ (m p).eval 0 = c ∧ (m p).eval 1 = c := by
  simp only [Contribution.round, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq]
  constructor
  · intro h
    exact ⟨(h 0).1,by simpa using (h 0).2,by simpa using (h 1).2⟩
  · rintro ⟨degree,lo,hi⟩ x
    simp [degree,lo,hi]

theorem complete_iff (ds : List Nat) (ms : List (List F → F[X])) (p : List F) (c : F) :
    (∀ xs : List F, xs.length = ds.length → Contribution.passAll ds ms p c xs = true) ↔
      endpoints ds ms p c := by
  induction ds generalizing ms p c with
  | nil => simp [Contribution.passAll,endpoints]
  | cons d ds ih =>
    cases ms with
    | nil =>
      simp only [endpoints,iff_false]
      intro h
      have impossible := h (0 :: List.replicate ds.length 0) (by simp)
      simp [Contribution.passAll] at impossible
    | cons m ms =>
      change _ ↔ _ ∧ _ ∧ _ ∧ _
      constructor
      · intro accepts
        have both (x : F) (xs : List F) (len : xs.length = ds.length) :
            Contribution.round d m p c x = true ∧
              Contribution.passAll ds ms (x :: p) ((m p).eval x) xs = true := by
          have h := accepts (x :: xs) (by simp [len])
          simpa only [pass_cons, Bool.and_eq_true] using h
        obtain ⟨deg,lo,hi⟩ := (round_all d m p c).mp fun x => (both x (List.replicate ds.length 0) (by simp)).1
        exact ⟨deg,lo,hi,fun x => (ih ms _ _).mp fun xs len => (both x xs len).2⟩
      · rintro ⟨degree,lo,hi,tail⟩ xs len
        cases xs with
        | nil => simp at len
        | cons x xs =>
          rw [pass_cons,Bool.and_eq_true]
          exact ⟨(round_all _ _ _ _).mpr ⟨degree,lo,hi⟩ x, (ih ms _ _).mpr (tail x) xs (by simpa using len)⟩

theorem finite_tape_iff (ds : List Nat) (ms : List (List F → F[X])) (p : List F) (c : F) :
    (∀ t : Fin ds.length → F, Contribution.passAll ds ms p c (List.ofFn t) = true) ↔
      endpoints ds ms p c := by
  rw [← complete_iff]
  constructor
  · intro keep xs len
    have eq : List.ofFn (fun j : Fin ds.length => xs.get (j.cast len.symm)) = xs := by
      apply List.ext_getElem <;> simp [len]
    rw [← eq]
    exact keep _
  · intro keep t; exact keep _ (by simp)

/-- The three coefficients actually sent by the stable prover, read as a polynomial. -/
noncomputable def polynomialOf (v : List F) : F[X] :=
  C (v.getD 0 0) + (C (v.getD 1 0) + C (v.getD 2 0) * X) * X

omit [DecidableEq F] in
private theorem quadratic (v : List F) : (polynomialOf v).natDegree ≤ 2 := by
  unfold polynomialOf
  compute_degree

variable [CharP F 2]

noncomputable def honest (w : Nat → F) (k : F) (R : Nat → Nat → F) (a : F) (rs : List F) : F[X] :=
  polynomialOf (Kt.sent w k R a rs (Kt.claimv w k R (a :: rs)))

theorem honest_eval (w : Nat → F) (k : F) (R : Nat → Nat → F) (a : F) (rs : List F) (t : F) :
    (honest w k R a rs).eval t = Kt.claimv w k (Kt.fold R t) rs := by
  have sent := ((Kt.tail_rounds w k).1 R a rs _ rfl t).2
  rw [← sent]
  simp [honest, polynomialOf, Kt.sent, Kt.coeffs, Kt.peval, Kt.fa, Kt.fm]
  ring

/-- At every honest prover table, the credited round accepts a fresh coordinate exactly
when it repeats the old coordinate or the two Boolean-folded tables give the same claim. -/
theorem round_on_table (w : Nat → F) (k : F) (R : Nat → Nat → F) (a : F) (rs : List F) (t : F) :
    Contribution.round 2 (fun _ => honest w k R a rs) [] (Kt.claimv w k R (a :: rs)) t = true ↔
      t = a ∨ Kt.claimv w k (Kt.fold R 0) rs = Kt.claimv w k (Kt.fold R 1) rs := by
  have deg : (honest w k R a rs).natDegree ≤ 2 := quadratic _
  simp only [Contribution.round, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq,
    deg, true_and, honest_eval, Kt.claim_fold, Kt.claim_split]
  set lo := Kt.hround w k R rs 0
  set hi := Kt.hround w k R rs 1
  have weight : (1 + a) * lo + a * hi = lo + a * (hi - lo) := by
    linear_combination (a * lo) * Kt.two_eq_zero' (F := F)
  rw [weight, add_right_inj]
  constructor
  · intro eq
    have zero : (t-a) * (hi-lo) = 0 := by rw [sub_mul,eq,sub_self]
    rcases mul_eq_zero.mp zero with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h).symm
  · rintro (rfl | h)
    · rfl
    · rw [h,sub_self,mul_zero,mul_zero]

omit [CharP F 2] in
/-- The selected #159 bound with its exact local condition on honest messages. -/
theorem schedule_bound [Fintype F] (k : Nat) (low : 4 ≤ k) (high : k ≤ 32)
    (ms hs : List (List F → F[X])) (v c : F) (different : c ≠ v)
    (degrees : List.Forall₂ (fun d h => ∀ past, (h past).natDegree ≤ d) (Contribution.sched k) hs)
    (complete : endpoints (Contribution.sched k) hs [] v) :
    let ds := Contribution.sched k
    let bad := Finset.univ.filter fun t : Fin ds.length → F =>
      Contribution.passAll ds ms [] c (List.ofFn t) = true ∧
        Contribution.track ms [] c (List.ofFn t) = Contribution.track hs [] v (List.ofFn t)
    (bad.card : ℚ) / ((Fintype.card F ^ ds.length : Nat) : ℚ) ≤
      (25 * k + 938 : ℚ) / Fintype.card F := by
  exact (Contribution.result k low high ms hs degrees c v
    ((finite_tape_iff _ _ _ _).mpr complete) different).2.1

abbrev Table (F : Type) := Nat → Nat → F

/-- #159 prepends fresh coordinates to the history. -/
def tableAt (R : Table F) : List F → Table F
  | [] => R
  | x :: past => Kt.fold (tableAt R past) x

noncomputable def messages (w : Nat → F) (k : F) (R : Table F) :
    List F → List (List F → F[X])
  | [] => []
  | a :: rs => (fun p => honest w k (tableAt R p) a rs) :: messages w k R rs

/-- Both round predicates accept this honest tape at every fold. -/
def tapeAgrees (w : Nat → F) (k : F) : Table F → List F → List F → Prop
  | _, [], [] => True
  | R, a :: rs, x :: xs =>
    (x = a ∨ Kt.claimv w k (Kt.fold R 0) rs = Kt.claimv w k (Kt.fold R 1) rs) ∧
      tapeAgrees w k (Kt.fold R x) rs xs
  | _, _, _ => False

theorem honest_tape (w : Nat → F) (k : F) (R : Table F) (rs past xs : List F)
    (len : xs.length = rs.length) :
    Contribution.passAll (List.replicate rs.length 2) (messages w k R rs) past
      (Kt.claimv w k (tableAt R past) rs) xs = true ↔ tapeAgrees w k (tableAt R past) rs xs := by
  induction rs generalizing past xs with
  | nil => cases xs <;> simp_all [Contribution.passAll,tapeAgrees]
  | cons a rs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [List.length_cons, List.replicate_succ, messages, pass_cons, Bool.and_eq_true, tapeAgrees]
      have h := round_on_table w k (tableAt R past) a rs x
      apply and_congr
      · simpa only [Contribution.round] using h
      · rw [honest_eval]
        exact ih (x :: past) xs (by simpa using len)

/-- Equality of Boolean-fold claims on all histories, including non-Boolean folds. -/
def equalFolds (w : Nat → F) (k : F) : Table F → List F → Prop
  | _, [] => True
  | R, _ :: rs =>
    Kt.claimv w k (Kt.fold R 0) rs = Kt.claimv w k (Kt.fold R 1) rs ∧
      ∀ x : F, equalFolds w k (Kt.fold R x) rs

theorem universal_tape (w : Nat → F) (k : F) (R : Table F) (rs past : List F) :
    (∀ xs : List F, xs.length = rs.length →
      Contribution.passAll (List.replicate rs.length 2) (messages w k R rs) past
        (Kt.claimv w k (tableAt R past) rs) xs = true) ↔ equalFolds w k (tableAt R past) rs := by
  have go : ∀ (tab : Table F) (weights : List F),
      (∀ xs : List F, xs.length = weights.length → tapeAgrees w k tab weights xs) ↔
        equalFolds w k tab weights := by
    intro tab weights
    induction weights generalizing tab with
    | nil =>
      constructor
      · intro _; trivial
      · intro _ xs hl; cases xs <;> simp_all [tapeAgrees]
    | cons a tail ih =>
      constructor
      · intro all
        have both (x : F) (xs : List F) (hl : xs.length = tail.length) :=
          all (x :: xs) (by simp [hl])
        have nx : a+1 ≠ a := by simp
        have same := (both (a+1) (List.replicate tail.length 0) (by simp)).1.resolve_left nx
        exact ⟨same,fun x => (ih _).mp fun xs hl => (both x xs hl).2⟩
      · rintro ⟨same,tailOK⟩ xs hl
        cases xs with
        | nil => simp at hl
        | cons x xs => exact ⟨Or.inr same,(ih _).mpr (tailOK x) xs (by simpa using hl)⟩
  apply Iff.trans _ (go _ _)
  exact forall_congr' fun xs => forall_congr' fun len => honest_tape w k R rs past xs len

end AnnexC.HonestSchedule
