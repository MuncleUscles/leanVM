import WhirCharge

namespace AnnexC.WhirSchedule
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open VerifierProgram AnnexC.WhirCharge
open scoped ENNReal

private theorem step {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β} {a n : Nat}
    {Q : α → Prop} {R : β → Prop} (hp : Charges p a Q)
    (hf : ∀ x, Q x → Charges (f x) (n-a) R) (ha : a ≤ n) : Charges (p >>= f) n R :=
  (hp.bind hf).mono (by omega) fun _ h => h

private theorem readE : Charges readScalar 1 (fun _ => True) := ⟨le_rfl,fun _ => trivial⟩
private theorem sampleE : Charges sampleChallenge 0 (fun _ => True) := fun _ => trivial
private theorem commitP (ht w : Nat) : Charges (readCommitment ht w) 1 (fun _ => True) := ⟨le_rfl,trivial⟩
private theorem queryP (i : Nat) (qs : List Nat) : Charges (queryOpenings i qs) 0 (fun _ => True) :=
  fun _ => trivial
private theorem requireP (P : Prop) [Decidable P] (n : Nat) :
    Charges (VerifierProgram.require P) n (fun _ => True) := by
  unfold VerifierProgram.require; split <;> trivial

theorem fold_round (s : WhirState) : Charges (foldRound s) 132
    (fun r => r.1.alphas.length = s.alphas.length + 1) := by
  refine step readE (fun _ _ => step readE (fun _ _ => step readE (fun _ _ => step readE (fun _ _ =>
    step (Charges.grind _) (fun _ _ => step sampleE (fun _ _ => step sampleE (fun _ _ => ?_) ?_) ?_) ?_)
    ?_) ?_) ?_) ?_
  · show (s.alphas++[_]).length = s.alphas.length + 1
    simp
  all_goals decide

theorem folds : ∀ (n : Nat) (s : WhirState), Charges (foldRounds n s) (132*n)
    (fun r => r.1.alphas.length = s.alphas.length+n)
  | 0, _ => rfl
  | n+1, s => by
    refine step (fold_round s) (fun r hr => ?_) ?_
    · obtain ⟨s',round⟩ := r
      refine step (folds n s') (fun r' hr' => ?_) ?_
      · obtain ⟨s'',rounds⟩ := r'
        show s''.alphas.length = s.alphas.length+(n+1)
        simp only at hr hr'
        omega
      · omega
    · omega

private theorem query_draws (depth : Nat) : ∀ fuel remaining, Charges (sampleQueriesAux depth fuel remaining) 0 (fun _ => True)
  | 0,_ => trivial
  | fuel+1,r => by
    unfold sampleQueriesAux
    split
    · trivial
    · refine step sampleE (fun c _ => step (query_draws depth fuel _) (fun _ _ => ?_) ?_) ?_
      all_goals trivial

private theorem plain_round (c : E) : Charges (sumcheckRoundPoly 3 c none) 2 (fun _ => True) := by
  refine step readE (fun _ _ => step (Charges.scalars _) (fun _ _ =>
    step (Charges.grind _) (fun _ _ => ?_) ?_) ?_) ?_
  all_goals trivial

private theorem tail_rounds (n : Nat) (c : E) :
    Charges (sumcheck c 3 (List.replicate n none)) (2*n) (fun _ => True) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    refine step (plain_round _) (fun _ _ => step sampleE (fun _ _ =>
      step (ih _) (fun _ _ => ?_) ?_) ?_) ?_
    all_goals first | trivial | omega

/-- Cost units are one post-grind error. A grind with b bits costs 2^b units.
At the final level the plain residual sumcheck has two reads per round and no nonce. -/
def schedule : Nat → List Whir.Level → Nat
  | _, [] => 0
  | μ,[lv] => 132*lv.fold + (2^(μ-lv.fold)+lv.fold) + 131072 + 2*(μ-lv.fold)
  | μ,lv::next::rest => 132*lv.fold + 1 + lv.fold + 32768 + 1 + 131072 + schedule (μ-lv.fold) (next::rest)

private theorem query_grind : Charges (grindProofOfWork Whir.queryGrindingBits) 131072 (fun _ => True) :=
  Charges.grind _

private theorem ood_grind : Charges (grindProofOfWork Whir.oodGrindingBits) 32768 (fun _ => True) :=
  Charges.grind _

set_option maxHeartbeats 650000 in
theorem levels (logN lane : Nat) (basis : List E → E) :
    ∀ (ls : List Whir.Level) (i : Nat) (s : WhirState) (μ : Nat), logN-s.alphas.length = μ →
      Charges (whirLevels logN lane basis i ls s) (schedule μ ls) (fun _ => True)
  | [],_,_,_,_ => trivial
  | [lv],i,s,μ,hμ => by
    simp only [schedule]
    generalize hn : 2^(μ-lv.fold) = N
    refine step (folds lv.fold s) (fun r hr => ?_) (by omega)
    obtain ⟨s',rs⟩ := r
    simp only at hr
    have hm : logN-s'.alphas.length = μ-lv.fold := by rw [hr]; omega
    have actualN : 2^(logN-s'.alphas.length) = N := by rw [hm,hn]
    refine step (Charges.scalars _) (fun _ _ => step query_grind (fun _ _ =>
      step (query_draws _ _ _) (fun qs _ => ?_) ?_) ?_) ?_
    · refine step (queryP i qs) (fun _ _ => step (requireP _ 0) (fun _ _ =>
        step (tail_rounds _ _) (fun _ _ => requireP _ _) ?_) ?_) ?_
      all_goals omega
    all_goals omega
  | lv::next::rest,i,s,μ,hμ => by
    simp only [schedule]
    refine step (folds lv.fold s) (fun r hr => ?_) (by omega)
    obtain ⟨s',rs⟩ := r
    simp only at hr
    have hm : logN-s'.alphas.length = μ-lv.fold := by rw [hr]; omega
    refine step (commitP _ _) (fun _ _ => step (Charges.scalars _) (fun _ _ =>
      step ood_grind (fun _ _ => step (Charges.samples _) (fun _ _ => step readE (fun _ _ =>
        step query_grind (fun _ _ => step (query_draws _ _ _) (fun qs _ => ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · refine step sampleE (fun _ _ => step (queryP i qs) (fun _ _ =>
        (levels logN lane basis (next::rest) (i+1) _ (μ-lv.fold) (by rw [glueLevel_alphas]; exact hm)).mono ?_
          (fun _ h => h)) ?_) ?_
      all_goals omega
    all_goals omega

/-- Finite exhaustive check over the exact sixty admitted stack-height/rate pairs at the pin. -/
theorem deployed (μ rate : Nat) (ls : List Whir.Level) (cfg : Whir.ladder μ rate = some ls) :
    schedule μ ls ≤ 953764 := by
  by_cases adm : Whir.Admissible μ rate
  · have all : ∀ μ < Whir.maxLogStack+1, ∀ r < 5, Whir.Admissible μ r →
        ∀ ls, Whir.ladder μ r = some ls → schedule μ ls ≤ 953764 := by decide +kernel
    exact all μ (Nat.lt_succ_of_le adm.2.1) rate (Nat.lt_succ_of_le adm.2.2.2) adm ls cfg
  · simp [Whir.ladder,adm] at cfg


open LeanVM.Protocol.Whir.Sound AnnexC.Interactive AnnexC.RingOpening

private theorem whir (μ rate : Nat) (target : E) (basis : List E → E) :
    Charges (verifyWhir μ rate target basis) 953764 (fun _ => True) := by
  unfold verifyWhir
  cases cfg : Whir.ladder μ rate with
  | none => trivial
  | some ls =>
    exact (levels μ _ basis ls 0 _ μ rfl).mono (deployed μ rate ls cfg) fun _ h => h

theorem stacked_charge (μ rate : Nat) (cs : List Verifier.StackClaim) :
    Charges (verifyStackedOpening μ rate cs) 953764 (fun _ => True) := by
  rw [verifyStackedOpening_nf]
  exact step (requireP _ 0) (fun _ _ => step sampleE (fun _ _ => whir _ _ _ _) (by decide)) (by decide)

private theorem erase {α : Type} (p : VerifierProgram α) (n : Nat)
    (bound : Charges (p.bind fun _ => .ret ()) n (fun _ => True)) : Charges p n (fun _ => True) := by
  induction p generalizing n with
  | ret | fail => trivial
  | read k ih => exact ⟨bound.1,fun x => ih x _ (bound.2 x)⟩
  | grind _ k ih | commit _ _ k ih => exact ⟨bound.1,ih _ bound.2⟩
  | sample k ih | query _ _ k ih => exact fun x => ih x _ (bound x)

theorem ghost_charge (μ rate : Nat) (cs : List Verifier.StackClaim) :
    Charges (verifyStackedOpeningG μ rate cs) 953764 (fun _ => True) := by
  apply erase
  rw [verifyStackedOpeningG_unit]
  exact stacked_charge _ _ _

noncomputable def openingError : ℝ≥0∞ := 65536 / (2 : ℝ≥0∞)^128 + 953764 * (2 : ℝ≥0∞)⁻¹^125

theorem certified_with_batch (batch : ℝ≥0∞)
    (bound : ∀ {μ rate n}, Whir.Admissible μ rate → n ≤ maxStackedClaims →
      eBatch n (Whir.Params.listMax₀ μ rate) ≤ batch)
    (layout : Layout) (rate : Nat) (adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : VerifierBound.Result) (v : E × (List E → E))
    {events : List Ev} (returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v))
    (S : Strategy) (h : List Ev) (root : ShapeOK₀ layout.stackLog rate (commits h))
    (form : WhirProbability.shaped (verifyStackedOpeningG layout.stackLog rate
      (WhirOpening.claims layout prior (oodClaim z y) r v)) S h) :
    let μ := layout.stackLog
    let cs := WhirOpening.claims layout prior (oodClaim z y) r v
    expect S (verifyStackedOpening μ rate cs) h (fun _ hist => indE
      (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits hist) 0), allHold q cs)) ≤ batch + 953764 * (2 : ℝ≥0∞)⁻¹^125 := by
  dsimp only
  let cs := WhirOpening.claims layout prior (oodClaim z y) r v
  by_cases ok : cs.length ≤ maxStackedClaims
  · rw [←verifyStackedOpeningG_unit,expect_bind]
    have prob := weighted_budget _ (WhirOpening.closing_spec layout rate adm prior z y r v returned)
      S h form ((2 : ℝ≥0∞)⁻¹^125) (fun l reach ne move at_ =>
        WhirOpening.group_budget _ _ _ _ _ _ _ _ returned h l reach ne move at_)
      953764 (ghost_charge _ _ _) root
    exact prob.trans (add_le_add (bound adm ok) le_rfl)
  · have no : ¬ StackedOk cs := ok
    rw [←verifyStackedOpeningG_unit]
    simp only [verifyStackedOpeningG]
    change expect S (((VerifierProgram.require (StackedOk cs)).bind _).bind _) h _ ≤ batch + 953764 * (2 : ℝ≥0∞)⁻¹^125
    simp [VerifierProgram.require,no,VerifierProgram.bind,expect,evaluate]

theorem certified_opening (layout : Layout) (rate : Nat) (adm : Whir.Admissible layout.stackLog rate)
    (prior : List ColumnClaim) (z : List E) (y : E) (r : VerifierBound.Result) (v : E × (List E → E))
    {events : List Ev} (returned : (ringSwitch r.2.1 r.2.2).after events = some (.ret v))
    (S : Strategy) (h : List Ev) (root : ShapeOK₀ layout.stackLog rate (commits h))
    (form : WhirProbability.shaped (verifyStackedOpeningG layout.stackLog rate
      (WhirOpening.claims layout prior (oodClaim z y) r v)) S h) :
    let μ := layout.stackLog
    let cs := WhirOpening.claims layout prior (oodClaim z y) r v
    expect S (verifyStackedOpening μ rate cs) h (fun _ hist => indE
      (¬∃ q ∈ Candidates μ rate (Whir.Params.thr0Of μ rate) (wordOf (commits hist) 0), allHold q cs)) ≤ openingError :=
  certified_with_batch _ (fun adm ok => WhirProbability.batch_cap adm ok)
    layout rate adm prior z y r v returned S h root form

end AnnexC.WhirSchedule
