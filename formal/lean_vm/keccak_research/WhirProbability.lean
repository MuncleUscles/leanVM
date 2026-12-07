import WhirOpening
import LeanVM.Protocol.Verifier.Cost

namespace AnnexC.WhirProbability
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open VerifierProgram AnnexC.Interactive AnnexC.RingOpening
open scoped ENNReal

private theorem avg_add (f : E → ℝ≥0∞) (b : ℝ≥0∞) :
    avgE (fun c => f c+b) ≤ avgE f + b := by
  have const := avgE_le_of_le (f:=fun _ => b) (c:=b) fun _ => le_rfl
  calc
    _ = avgE f + avgE (fun _ => b) := by unfold avgE; rw [Finset.sum_add_distrib,mul_add]
    _ ≤ _ := add_le_add le_rfl const

private theorem room (n m : Nat) (lt : m < n) (d : ℝ≥0∞) :
    d + m*d ≤ n*d := by
  have h : ((m+1 : Nat) : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast lt
  have hh : ((m+1 : Nat) : ℝ≥0∞)*d ≤ (n : ℝ≥0∞)*d := by gcongr
  simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm] using hh

/-- Only commitments actually visited by this strategy have to have the declared width. -/
def shaped {α : Type} (P : VerifierProgram α) (S : Strategy) (h : List Ev) : Prop :=
  ∀ l ht w k, P.Reach h l → P.after l = some (.commit ht w k) → WellShaped w (S.word (h++l))

/-- The expected indicator of a false postcondition is bounded by the initial potential
and a charge for each possible prover move. Query and challenge steps use the supermartingale
inequality directly. The cost is an upper bound on the number of moves. -/
theorem budget {α : Type} (P : VerifierProgram α) {Pre : List Ev → Prop} {Post : α → List Ev → Prop}
    {ε L T : ℝ≥0∞} (cert : Spec P Pre Post ε L T) (S : Strategy) (h : List Ev)
    (shape : shaped P S h) (d : ℝ≥0∞)
    (charge : ∀ l, P.Reach h l → l ≠ [] → EndsMove l → cert.D h l → cert.V h l ≤ d)
    (ht n : Nat) (cost : CostLE ht P n) (start : Pre h) :
    expect S P h (fun a hist => indE (¬ Post a hist)) ≤ L + n*d := by
  classical
  let pay := fun a hist => indE (¬ Post a hist)
  have run (p : VerifierProgram α) (l : List Ev) (reach : P.Reach h l) (at_ : P.after l = some p)
      (n : Nat) (cs : CostLE ht p n) :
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
      have d' : n-4 ≤ n := Nat.sub_le _ _
      calc
        _ ≤ avgE (fun c => cert.V h (l++[.sample c]) + (n-4 : Nat)*d) := by
          apply avgE_mono; intro c
          simpa only [List.append_assoc] using ih c (l++[.sample c]) (reach.sample c at_) (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) _ (cs.2 c)
        _ ≤ _ := (avg_add _ _).trans (add_le_add (cert.sample reach at_) (by gcongr))
    | query i ps k ih =>
      simp only [expect,evaluate]
      cases ha : answer (h++l) i ps with
      | none => exact zero_le
      | some rows =>
        have step := ih rows (l++[.query rows]) (reach.query at_ ha) (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) _ (cs.2 rows)
        simpa only [List.append_assoc] using step.trans (add_le_add (cert.query reach at_ ha) (by gcongr; exact Nat.sub_le _ _))
    | read k ih =>
      let x := S.msg (h++l)
      let e := Ev.read x
      have re := reach.read x at_
      have hn : n-1 < n := by have := cs.1; omega
      by_cases good : cert.D h l
      · have val := charge (l++[e]) re (by simp) (by simp [e,EndsMove]) (cert.read x reach at_ good)
        have bounded := ih x (l++[e]) re (by rw [after_append_single _ at_]; simp [e,VerifierProgram.after]) _ (cs.2 x)
        have total := (add_le_add val le_rfl).trans (room _ _ hn d)
        simpa only [expect,evaluate,List.append_assoc,e] using bounded.trans (total.trans le_add_self)
      · apply le_trans (cap _ _ _ _ 1 (fun _ _ => indE_le_one _))
        exact (cert.moveEnd reach at_ trivial good).trans le_self_add
    | grind bits k ih =>
      let e := Ev.grind bits
      have re := reach.grind at_
      have hn : n-5 < n := by have := cs.1; omega
      by_cases good : cert.D h l
      · have val := charge (l++[e]) re (by simp) (by simp [e,EndsMove]) (cert.grind reach at_ good)
        have bounded := ih (l++[e]) re (by rw [after_append_single _ at_]; simp [e,VerifierProgram.after]) _ (cs.2)
        have total := (add_le_add val le_rfl).trans (room _ _ hn d)
        simpa only [expect,evaluate,List.append_assoc,e] using bounded.trans (total.trans le_add_self)
      · apply le_trans (cap _ _ _ _ 1 (fun _ _ => indE_le_one _))
        exact (cert.moveEnd reach at_ trivial good).trans le_self_add
    | commit hh w k ih =>
      let word := S.word (h++l)
      let e := Ev.commit hh w word
      have form := shape l hh w k reach at_
      have re := reach.commit word at_ form
      have hn : n-2 < n := by have := cs.2.1; omega
      by_cases good : cert.D h l
      · have val := charge (l++[e]) re (by simp) (by simp [e,EndsMove]) (cert.commit word reach at_ form good)
        have bounded := ih (l++[e]) re (by rw [after_append_single _ at_]; simp [e,VerifierProgram.after]) _ (cs.2.2)
        have total := (add_le_add val le_rfl).trans (room _ _ hn d)
        simpa only [expect,evaluate,List.append_assoc,e] using bounded.trans (total.trans le_add_self)
      · apply le_trans (cap _ _ _ _ 1 (fun _ _ => indE_le_one _))
        exact (cert.moveEnd reach at_ trivial good).trans le_self_add
  simpa only [List.append_nil] using (run P [] .nil (by simp [VerifierProgram.after]) n cost).trans (add_le_add (cert.start_V h start) le_rfl)

open LeanVM.Protocol.Whir.Sound

private theorem cost_erase {α : Type} (p : VerifierProgram α) (height n : Nat)
    (bound : CostLE height (p.bind (fun _ => .ret ())) n) : CostLE height p n := by
  induction p generalizing n with
  | ret | fail => trivial
  | read k ih => exact ⟨bound.1,fun x => ih x _ (bound.2 x)⟩
  | sample k ih => exact ⟨bound.1,fun x => ih x _ (bound.2 x)⟩
  | grind _ k ih => exact ⟨bound.1,ih _ bound.2⟩
  | commit _ _ k ih => exact ⟨bound.1,bound.2.1,ih _ bound.2.2⟩
  | query _ _ k ih => exact ⟨bound.1,fun x => ih x _ (bound.2 x)⟩

theorem opening_cost (μ rate : Nat) (cs : List Verifier.StackClaim) :
    CostLE costHeight (verifyStackedOpeningG μ rate cs) 43144 := by
  apply cost_erase
  rw [verifyStackedOpeningG_unit]
  apply costs_verifyStackedOpening μ rate cs whirBound
  intro levels hl
  have b := ladder_cost μ rate levels hl
  exact ⟨b.1,b.2.2.1,b.2.2.2⟩

theorem opening_grind {μ rate : Nat} {cs : List Verifier.StackClaim} {h l : List Ev}
    (reach : (verifyStackedOpeningG μ rate cs).Reach h l) : grindBits l ≤ 17 := by
  cases reach with
  | grind prev at_ =>
    have actual := after_bind_of_after (fun _ => .ret ()) _ _ at_
    rw [verifyStackedOpeningG_unit] at actual
    have allowed := (moves_verifyStackedOpening_le (B:=17) (by decide) μ rate cs).after actual
    simpa [grindBits] using allowed.1
  | nil | read | sample | query | commit => simp [grindBits]

private theorem undiscount (n : Nat) (hn : n ≤ 17) (x : ℝ≥0∞)
    (le : (2 : ℝ≥0∞)⁻¹^n * x ≤ (2 : ℝ≥0∞)⁻¹^125) : x ≤ (2 : ℝ≥0∞)⁻¹^108 := by
  have c : (2:ℝ≥0∞)^17 * ((2:ℝ≥0∞)⁻¹)^17 = 1 := by
    rw [←mul_pow,ENNReal.mul_inv_cancel (by norm_num) (by finiteness),one_pow]
  have low : (2 : ℝ≥0∞)⁻¹^17 ≤ (2 : ℝ≥0∞)⁻¹^n :=
    pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.2 one_le_two) hn
  calc x = (2:ℝ≥0∞)^17 * (((2:ℝ≥0∞)⁻¹)^17*x) := by rw [←mul_assoc,c,one_mul]
       _ ≤ (2:ℝ≥0∞)^17 * ((2:ℝ≥0∞)⁻¹)^125 := by
         have mid : (2:ℝ≥0∞)⁻¹^17*x ≤ (2:ℝ≥0∞)⁻¹^n*x := by gcongr
         gcongr; exact mid.trans le
       _ = (2:ℝ≥0∞)⁻¹^108 := by
         rw [show 125 = 17 + 108 by decide,pow_add,←mul_assoc,c,one_mul]

/-- At the actual WHIR call, if there is no nearby stack satisfying the supplied claims,
the honest-uniform interactive verifier accepts with probability at most the initial batching
lead plus 43,144 times 2^-108. The proof uses the native query-cost ceiling and all native grinds. -/
theorem opening_probability (layout : Layout) (rate : Nat) (adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : VerifierBound.Result) (v : E × (List E → E))
    {events : List Ev} (returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v))
    (S : Strategy) (h : List Ev) (root : ShapeOK₀ layout.stackLog rate (commits h))
    (form : shaped (verifyStackedOpeningG layout.stackLog rate
      (WhirOpening.claims layout prior (oodClaim z y) r v)) S h) :
    let μ := layout.stackLog
    let cs := WhirOpening.claims layout prior (oodClaim z y) r v
    expect S (verifyStackedOpeningG μ rate cs) h (fun _ hist => indE
      (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits hist) 0), allHold q cs)) ≤
      eBatch cs.length (Whir.Params.listMax₀ μ rate) + 43144 * (2 : ℝ≥0∞)⁻¹^108 := by
  apply budget _ (WhirOpening.closing_spec layout rate adm prior z y r v returned) S h form _ _
      costHeight 43144 (opening_cost _ _ _) root
  intro l reach ne move ok
  exact undiscount _ (opening_grind reach) _ (WhirOpening.group_budget _ _ _ _ _ _ _ _ returned h l reach ne move ok)

/-- The batching lead is at most 65,536 / 2^128 for every claim list passing the
deployed size check, by the arithmetic of the actual admissible ladder. -/
theorem batch_cap {μ rate : Nat} (adm : Whir.Admissible μ rate) {n : Nat} (len : n ≤ maxStackedClaims) :
    eBatch n (Whir.Params.listMax₀ μ rate) ≤ 65536 / (2 : ℝ≥0∞)^128 := by
  have num : (n-1)*Whir.Params.listMax₀ μ rate ≤ 65536 := by
    refine le_trans (Nat.mul_le_mul_right _ (show n-1 ≤ maxStackedClaims+1 by omega)) ?_
    exact Whir.Params.lambda_row adm
  unfold eBatch
  rw [card_E,Nat.cast_pow,Nat.cast_ofNat]
  have lift : (((n-1)*Whir.Params.listMax₀ μ rate : Nat) : ℝ≥0∞) ≤ 65536 := by exact_mod_cast num
  gcongr

noncomputable def openingError : ℝ≥0∞ := 65536 / (2 : ℝ≥0∞)^128 + 43144 * (2 : ℝ≥0∞)⁻¹^108

/-- On the real verifier, after a legitimate opening prefix, the no-witness event uses
the original unit-returning WHIR program. Overlong claim lists reject immediately. -/
theorem real_opening (layout : Layout) (rate : Nat) (adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : VerifierBound.Result) (v : E × (List E → E))
    {events : List Ev} (returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v))
    (S : Strategy) (h : List Ev) (root : ShapeOK₀ layout.stackLog rate (commits h))
    (form : shaped (verifyStackedOpeningG layout.stackLog rate
      (WhirOpening.claims layout prior (oodClaim z y) r v)) S h) :
    let μ := layout.stackLog
    let cs := WhirOpening.claims layout prior (oodClaim z y) r v
    expect S (verifyStackedOpening μ rate cs) h (fun _ hist => indE
      (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits hist) 0), allHold q cs)) ≤ openingError := by
  dsimp only
  let cs := WhirOpening.claims layout prior (oodClaim z y) r v
  by_cases ok : cs.length ≤ maxStackedClaims
  · rw [←verifyStackedOpeningG_unit,expect_bind]
    exact (opening_probability _ _ adm _ _ _ _ _ returned S h root form).trans
      (add_le_add (batch_cap adm ok) le_rfl)
  · have no : ¬ StackedOk cs := ok
    rw [←verifyStackedOpeningG_unit]
    simp only [verifyStackedOpeningG]
    change expect S (((VerifierProgram.require (StackedOk cs)).bind _).bind _) h _ ≤ openingError
    simp [VerifierProgram.require,no,VerifierProgram.bind,expect,evaluate]

end AnnexC.WhirProbability
