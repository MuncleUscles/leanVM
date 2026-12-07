import WhirProbability
/-! Charge the post-grind error of each actual prover message at its own grind level.
Queries and uniform verifier challenges spend no prover-message charge. -/
namespace AnnexC.WhirCharge
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open VerifierProgram AnnexC.Interactive AnnexC.RingOpening
open scoped ENNReal

def Charges {α : Type} : VerifierProgram α → Nat → (α → Prop) → Prop
  | .ret a, _, Q => Q a
  | .fail, _, _ => True
  | .read k, n, Q => 1 ≤ n ∧ ∀ x, Charges (k x) (n-1) Q
  | .sample k, n, Q => ∀ x, Charges (k x) n Q
  | .grind b k, n, Q => 2^b ≤ n ∧ Charges k (n-2^b) Q
  | .commit _ _ k, n, Q => 1 ≤ n ∧ Charges k (n-1) Q
  | .query _ _ k, n, Q => ∀ rows, Charges (k rows) n Q

namespace Charges
theorem mono {α : Type} {p : VerifierProgram α} {n m : Nat} {Q R : α → Prop}
    (hp : Charges p n Q) (le : n ≤ m) (post : ∀ a, Q a → R a) : Charges p m R := by
  induction p generalizing n m with
  | ret a => exact post a hp
  | fail => trivial
  | read k ih => exact ⟨hp.1.trans le,fun x => ih x (hp.2 x) (Nat.sub_le_sub_right le _)⟩
  | grind b k ih | commit _ _ k ih =>
    exact ⟨hp.1.trans le,ih hp.2 (Nat.sub_le_sub_right le _)⟩
  | query _ _ k ih | sample k ih => exact fun x => ih x (hp x) le

theorem bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {n m : Nat}
    {Q : α → Prop} {R : β → Prop} (hp : Charges p n Q)
    (hf : ∀ a, Q a → Charges (f a) m R) : Charges (p.bind f) (n+m) R := by
  induction p generalizing n with
  | ret a => exact (hf a hp).mono (by omega) fun _ h => h
  | fail => trivial
  | query _ _ k ih | sample k ih => exact fun x => ih x (hp x)
  | read k ih =>
    refine ⟨by have := hp.1; omega,fun x => ?_⟩
    have := ih x (hp.2 x)
    rwa [show n-1+m = n+m-1 by have := hp.1; omega] at this
  | grind b k ih =>
    refine ⟨by have := hp.1; omega,?_⟩
    have := ih hp.2
    rwa [show n-2^b+m = n+m-2^b by have := hp.1; omega] at this
  | commit ht w k ih =>
    refine ⟨by have := hp.1; omega,?_⟩
    have := ih hp.2
    rwa [show n-1+m = n+m-1 by have := hp.1; omega] at this

theorem scalars (n : Nat) : Charges (VerifierProgram.readScalars n) n (fun _ => True) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨by omega,fun a => ?_⟩
    exact (ih.bind (m:=0) (f:=fun xs => .ret (a::xs)) (fun _ _ => trivial)).mono (by omega) fun _ h => h

theorem samples (n : Nat) : Charges (VerifierProgram.sampleChallenges n) 0 (fun _ => True) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro a
    exact ih.bind (m:=0) (f:=fun xs => .ret (a::xs)) (fun _ _ => trivial)

theorem grind (b : Nat) : Charges (grindProofOfWork b) (if b=0 then 0 else 2^b) (fun _ => True) := by
  by_cases z : b = 0 <;> simp [grindProofOfWork,z,Charges]
end Charges

/-- Turn the deployed per-group post-grind certificate into a charge for the actual last move. -/
theorem remove_grind (b : Nat) (x bound : ℝ≥0∞) (le : (2 : ℝ≥0∞)⁻¹^b * x ≤ bound) :
    x ≤ ((2^b : Nat) : ℝ≥0∞)*bound := by
  have inv : (2:ℝ≥0∞)^b * ((2:ℝ≥0∞)⁻¹)^b = 1 := by
    rw [←mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_pow]
  rw [Nat.cast_pow,Nat.cast_ofNat]
  calc x = (2:ℝ≥0∞)^b * (((2:ℝ≥0∞)⁻¹)^b*x) := by rw [←mul_assoc,inv,one_mul]
       _ ≤ _ := mul_le_mul_of_nonneg_left le zero_le

private theorem avg_add (f : E → ℝ≥0∞) (b : ℝ≥0∞) :
    avgE (fun c => f c+b) ≤ avgE f + b := by
  have const := avgE_le_of_le (f:=fun _ => b) (c:=b) fun _ => le_rfl
  calc
    _ = avgE f + avgE (fun _ => b) := by unfold avgE; rw [Finset.sum_add_distrib,mul_add]
    _ ≤ _ := add_le_add le_rfl const


private theorem spend (k n : Nat) (hk : k ≤ n) (d : ℝ≥0∞) :
    (k : ℝ≥0∞)*d + ((n-k : Nat) : ℝ≥0∞)*d ≤ (n : ℝ≥0∞)*d := by
  rw [←add_mul,←Nat.cast_add,Nat.add_sub_cancel' hk]

open WhirProbability

theorem weighted_budget {α : Type} (P : VerifierProgram α) {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
    {ε L T : ℝ≥0∞} (cert : Spec P Pre Post ε L T) (S : Strategy) (h : List Ev)
    (shape : shaped P S h) (d : ℝ≥0∞)
    (charge : ∀ l, P.Reach h l → l ≠ [] → EndsMove l → cert.D h l → (2 : ℝ≥0∞)⁻¹^(grindBits l) * cert.V h l ≤ d)
    (n : Nat) (cost : Charges P n (fun _ => True)) (start : Pre h) :
    expect S P h (fun a hist => indE (¬ Post a hist)) ≤ L + n*d := by
  classical
  let pay := fun a hist => indE (¬ Post a hist)
  have run (p : VerifierProgram α) (l : List Ev) (reach : P.Reach h l) (at_ : P.after l = some p)
      (n : Nat) (cs : Charges p n (fun _ => True)) :
      expect S p (h++l) pay ≤ cert.V h l + n*d := by
    induction p generalizing l n with
    | ret a =>
      by_cases good : cert.D h l
      · have val := cert.post reach at_ good
        exact (indE_of_not (not_not_intro val)).le.trans zero_le
      · exact (indE_le_one _).trans ((cert.retEnd reach at_ good).trans le_self_add)
    | fail => exact zero_le
    | sample k ih =>
      change avgE _ ≤ _
      calc
        _ ≤ avgE (fun c => cert.V h (l++[.sample c]) + n*d) := by
          apply avgE_mono; intro c
          simpa only [List.append_assoc] using ih c (l++[.sample c]) (reach.sample c at_) (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) _ (cs c)
        _ ≤ _ := (avg_add _ _).trans (add_le_add (cert.sample reach at_) le_rfl)
    | query i ps k ih =>
      simp only [expect,evaluate]
      cases ha : answer (h++l) i ps with
      | none => exact zero_le
      | some rows =>
        have step := ih rows (l++[.query rows]) (reach.query at_ ha) (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) _ (cs rows)
        simpa only [List.append_assoc] using step.trans (add_le_add (cert.query reach at_ ha) le_rfl)
    | read k ih =>
      let x := S.msg (h++l)
      let e := Ev.read x
      have re := reach.read x at_
      by_cases good : cert.D h l
      · have val := charge (l++[e]) re (by simp) (by simp [e,EndsMove]) (cert.read x reach at_ good)
        have bounded := ih x (l++[e]) re (by rw [after_append_single _ at_]; simp [e,VerifierProgram.after]) _ (cs.2 x)
        have v := remove_grind _ _ d val
        have costed : cert.V h (l++[e]) ≤ ((1 : Nat) : ℝ≥0∞)*d := by
          simpa [e,grindBits] using v
        have total := (add_le_add costed le_rfl).trans (spend _ _ cs.1 d)
        simpa only [expect,evaluate,List.append_assoc,e] using bounded.trans (total.trans le_add_self)
      · apply le_trans (cap _ _ _ _ 1 (fun _ _ => indE_le_one _))
        exact (cert.moveEnd reach at_ trivial good).trans le_self_add
    | grind bits k ih =>
      let e := Ev.grind bits
      have re := reach.grind at_
      by_cases good : cert.D h l
      · have val := charge (l++[e]) re (by simp) (by simp [e,EndsMove]) (cert.grind reach at_ good)
        have bounded := ih (l++[e]) re (by rw [after_append_single _ at_]; simp [e,VerifierProgram.after]) _ (cs.2)
        have v := remove_grind _ _ d val
        have costed : cert.V h (l++[e]) ≤ ((2^bits : Nat) : ℝ≥0∞)*d := by
          simpa [e,grindBits] using v
        have total := (add_le_add costed le_rfl).trans (spend _ _ cs.1 d)
        simpa only [expect,evaluate,List.append_assoc,e] using bounded.trans (total.trans le_add_self)
      · apply le_trans (cap _ _ _ _ 1 (fun _ _ => indE_le_one _))
        exact (cert.moveEnd reach at_ trivial good).trans le_self_add
    | commit hh w k ih =>
      let word := S.word (h++l)
      let e := Ev.commit hh w word
      have form := shape l hh w k reach at_
      have re := reach.commit word at_ form
      by_cases good : cert.D h l
      · have val := charge (l++[e]) re (by simp) (by simp [e,EndsMove]) (cert.commit word reach at_ form good)
        have bounded := ih (l++[e]) re (by rw [after_append_single _ at_]; simp [e,VerifierProgram.after]) _ (cs.2)
        have v := remove_grind _ _ d val
        have costed : cert.V h (l++[e]) ≤ ((1 : Nat) : ℝ≥0∞)*d := by
          simpa [e,grindBits] using v
        have total := (add_le_add costed le_rfl).trans (spend _ _ cs.1 d)
        simpa only [expect,evaluate,List.append_assoc,e] using bounded.trans (total.trans le_add_self)
      · apply le_trans (cap _ _ _ _ 1 (fun _ _ => indE_le_one _))
        exact (cert.moveEnd reach at_ trivial good).trans le_self_add
  simpa only [List.append_nil] using (run P [] .nil (by simp [VerifierProgram.after]) n cost).trans (add_le_add (cert.start_V h start) le_rfl)

end AnnexC.WhirCharge
