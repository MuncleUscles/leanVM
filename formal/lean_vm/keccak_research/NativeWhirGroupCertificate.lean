import SubmittedWhirGroup
import WeightedExecution

namespace AnnexC.NativeWhirGroupCertificate
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.LeanIsa LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.Whir.Sound VerifierProgram AnnexC.Interactive AnnexC.RingOpening
open B_c6a7777509c30a5cc49f5aa6a1abce267a5addbf13b7bed7b0381991cbb81ed9.AnnexC.WhirGroupCertificate (Bound opening)
open B_c6a7777509c30a5cc49f5aa6a1abce267a5addbf13b7bed7b0381991cbb81ed9.AnnexC.WhirMessageLedger (folds price)
open scoped ENNReal

/-- Every node of the upstream escape certificate gives a derivation indexed by the
actual expected bad-event payoff at that history. No independent bound on the final
payoff is an input. Authenticated queries use the exact earlier committed word. -/
theorem tree {A : Type} (P : VerifierProgram A) {Pre : List Ev → Prop}
    {Post : A → List Ev → Prop} {d L T : ℝ≥0∞} (sp : Spec P Pre Post d L T)
    (S : Strategy) (h : List Ev) (shape : WhirProbability.shaped P S h) (n : Nat)
    (charges : WhirCharge.Charges P n (fun _ => True)) :
    Bound E d (expect S P h (fun a hist => indE (¬Post a hist))) (sp.V h []) n := by
  let pay := fun a hist => indE (¬Post a hist)
  have localTree (p : VerifierProgram A) (l : List Ev) (reach : P.Reach h l)
      (at_ : P.after l = some p) (n : Nat) (cost : WhirCharge.Charges p n (fun _ => True)) :
      Bound E d (expect S p (h++l) pay) (sp.V h l) n := by
    induction p generalizing l n with
    | ret a =>
      apply Bound.terminal
      by_cases good : sp.D h l
      · exact (indE_of_not (not_not_intro (sp.post reach at_ good))).le.trans zero_le
      · exact (indE_le_one _).trans (sp.retEnd reach at_ good)
    | fail => exact .terminal zero_le
    | sample k ih =>
      apply Bound.draw _ _ (sp.sample reach at_)
      intro x
      simpa only [List.append_assoc] using ih x (l++[.sample x]) (reach.sample x at_)
        (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) n (cost x)
    | query i ps k ih =>
      simp only [expect,evaluate]
      cases ha : answer (h++l) i ps with
      | none => exact .terminal zero_le
      | some rs =>
        apply Bound.authenticated (sp.query reach at_ ha)
        simpa only [expect,List.append_assoc] using ih rs (l++[.query rs]) (reach.query at_ ha)
          (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) n (cost rs)
    | read k ih =>
      let x := S.msg (h++l)
      have re := reach.read x at_
      by_cases good : sp.D h l
      · have child := ih x (l++[.read x]) re
          (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) _ (cost.2 x)
        have val := sp.bound re (by simp) (by simp [EndsMove]) (sp.read x reach at_ good)
        have step : sp.V h (l++[.read x]) ≤ d := by simpa [grindBits] using val
        have node := Bound.readOrCommit (v:=sp.V h l) cost.1 step child
        simpa only [expect,evaluate,List.append_assoc,x] using node
      · exact .terminal ((cap _ _ _ _ 1 (fun _ _ => indE_le_one _)).trans (sp.moveEnd reach at_ trivial good))
    | grind b k ih =>
      have re := reach.grind at_
      by_cases good : sp.D h l
      · have child := ih (l++[.grind b]) re
          (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) _ cost.2
        have val := sp.bound re (by simp) (by simp [EndsMove]) (sp.grind reach at_ good)
        have step : (2:ℝ≥0∞)⁻¹^b * sp.V h (l++[.grind b]) ≤ d := by simpa [grindBits] using val
        have node := Bound.grind (v:=sp.V h l) b cost.1 step child
        simpa only [expect,evaluate,List.append_assoc] using node
      · exact .terminal ((cap _ _ _ _ 1 (fun _ _ => indE_le_one _)).trans (sp.moveEnd reach at_ trivial good))
    | commit ht w k ih =>
      let word := S.word (h++l)
      have hw := shape l ht w k reach at_
      have re := reach.commit word at_ hw
      by_cases good : sp.D h l
      · have child := ih (l++[.commit ht w word]) re
          (by rw [after_append_single _ at_]; simp [VerifierProgram.after]) _ cost.2
        have val := sp.bound re (by simp) (by simp [EndsMove]) (sp.commit word reach at_ hw good)
        have step : sp.V h (l++[.commit ht w word]) ≤ d := by simpa [grindBits] using val
        have node := Bound.readOrCommit (v:=sp.V h l) cost.1 step child
        simpa only [expect,evaluate,List.append_assoc,word] using node
      · exact .terminal ((cap _ _ _ _ 1 (fun _ _ => indE_le_one _)).trans (sp.moveEnd reach at_ trivial good))
  simpa only [List.append_nil] using localTree P [] .nil (by simp [VerifierProgram.after]) n charges

theorem schedule_price : ∀ (μ : Nat) (ls : List Whir.Level),
    WhirSchedule.schedule μ ls = price μ (ls.map Whir.Level.fold)
  | _, [] => rfl
  | _, [_] => rfl
  | μ, a::b::cs => by
    change _ + WhirSchedule.schedule (μ-a.fold) (b::cs) =
      _ + price (μ-a.fold) ((b::cs).map Whir.Level.fold)
    rw [schedule_price (μ-a.fold) (b::cs)]

/-- Exact fold coordinates of all sixty deployed ladders, including the inverse rate. -/
theorem geometry (μ rate : Nat) (ls : List Whir.Level) (cfg : Whir.ladder μ rate = some ls) :
    ls.map Whir.Level.fold = folds μ := by
  by_cases adm : Whir.Admissible μ rate
  · have all : ∀ m < Whir.maxLogStack+1, ∀ r < 5, Whir.Admissible m r →
        ∀ ls, Whir.ladder m r = some ls → ls.map Whir.Level.fold = folds m := by decide +kernel
    exact all μ (Nat.lt_succ_of_le adm.2.1) rate (Nat.lt_succ_of_le adm.2.2.2) adm ls cfg
  · simp [Whir.ladder,adm] at cfg

private theorem whir_cost (μ rate : Nat) (target : E) (basis : List E → E) :
    WhirCharge.Charges (verifyWhir μ rate target basis) (price μ (folds μ)) (fun _ => True) := by
  unfold verifyWhir
  cases cfg : Whir.ladder μ rate with
  | none => trivial
  | some ls =>
    rw [← geometry μ rate ls cfg, ← schedule_price]
    exact WhirSchedule.levels μ _ basis ls 0 _ μ rfl

theorem stacked_cost (μ rate : Nat) (cs : List Verifier.StackClaim) :
    WhirCharge.Charges (verifyStackedOpening μ rate cs) (price μ (folds μ)) (fun _ => True) := by
  rw [verifyStackedOpening_nf]
  unfold VerifierProgram.require
  split
  · exact fun _ => whir_cost _ _ _ _
  · trivial

private theorem erase {A : Type} (p : VerifierProgram A) (n : Nat)
    (hp : WhirCharge.Charges (p.bind fun _ => .ret ()) n (fun _ => True)) :
    WhirCharge.Charges p n (fun _ => True) := by
  induction p generalizing n with
  | ret | fail => trivial
  | read k ih => exact ⟨hp.1,fun x => ih x _ (hp.2 x)⟩
  | grind _ k ih | commit _ _ k ih => exact ⟨hp.1,ih _ hp.2⟩
  | sample k ih | query _ _ k ih => exact fun x => ih x _ (hp x)

theorem certified : RootSoundness.OpeningBound WhirSchedule.openingError := by
  intro layout rate adm prior z y r v events returned S h root form
  dsimp only
  let μ := layout.stackLog
  let cs := WhirOpening.claims layout prior (oodClaim z y) r v
  let P := verifyStackedOpeningG μ rate cs
  by_cases ok : cs.length ≤ maxStackedClaims
  · have charged : WhirCharge.Charges P (price μ (folds μ)) (fun _ => True) := by
      apply erase
      change WhirCharge.Charges ((verifyStackedOpeningG μ rate cs).bind fun _ => .ret ()) _ _
      rw [verifyStackedOpeningG_unit]
      exact stacked_cost μ rate cs
    let cert := WhirOpening.closing_spec layout rate adm prior z y r v returned
    have b := opening μ adm.1 adm.2.1 ((cert.start_V h root).trans (WhirProbability.batch_cap adm ok))
      (tree P cert S h form _ charged)
    rw [←verifyStackedOpeningG_unit,expect_bind]
    exact b
  · have no : ¬ StackedOk cs := ok
    rw [←verifyStackedOpeningG_unit]
    simp only [verifyStackedOpeningG]
    change expect S (((VerifierProgram.require (StackedOk cs)).bind _).bind _) h _ ≤ _
    simp [VerifierProgram.require,no,expect,evaluate]

/-- The selected portable theorem is used under the actual signed verifier entry point.
The eight announcements, nearby stack and complete padded rows are those of the native run. -/
theorem signed_all (prog : LeanIsaProgram) (input : PublicInput) (W : SignedVerifier.WireProver)
    (words : ∀ l lr, (readAnnouncedSizes (bytecodeWords prog)).Reach [] l →
      (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret lr) →
      RootSoundness.validWords lr.1 lr.2 (publicInputDigest input) W.decoded l) :
    SignedVerifier.rawExpect W (fun z t => indE (¬AnnouncedSoundness.good prog z t))
      (RootSoundness.observed (bytecodeWords prog) (publicInputDigest input)) [] ≤ ((2 : ℝ≥0∞)⁻¹)^105 :=
  AnnouncedSoundness.signed_all_of_bound _ _ certified WeightedExecution.uniform_bound prog input W words

end AnnexC.NativeWhirGroupCertificate
