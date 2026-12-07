module

public import PublicStatement
public import VerifierSubstitution
public import LeanVM.Protocol.EndToEnd.Complete.TableMath

/-! The instance point supplied to Annex C by the pinned table verifier. -/

@[expose] public section
namespace AnnexC.TablePoint

open AnnexC.Interactive AnnexC.Native AnnexC.VerifierBound
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open scoped ENNReal

/-- Average over a vector of fresh native field challenges, in draw order. -/
noncomputable def uniform : Nat → (List E → ℝ≥0∞) → ℝ≥0∞
  | 0, f => f []
  | n+1, f => avgE fun x => uniform n (fun xs => f (x :: xs))

private theorem avg_exchange (f : E → E → ℝ≥0∞) :
    avgE (fun x => avgE (f x)) = avgE (fun y => avgE (fun x => f x y)) := by
  simp only [avgE, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem uniform_exchange (n : Nat) (f : E → List E → ℝ≥0∞) :
    avgE (fun x => uniform n (f x)) = uniform n (fun xs => avgE (fun x => f x xs)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [uniform]
    rw [avg_exchange]
    exact congrArg avgE (funext fun y => ih (fun x xs => f x (y::xs)))

private theorem uniform_snoc (n : Nat) (f : List E → ℝ≥0∞) :
    uniform (n+1) f = uniform n (fun xs => avgE (fun x => f (xs ++ [x]))) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    change avgE _ = avgE _
    exact congrArg avgE (funext fun y => ih (fun xs => f (y::xs)))

private theorem uniform_reverse (n : Nat) (f : List E → ℝ≥0∞) :
    uniform n (fun xs => f xs.reverse) = uniform n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [uniform, List.reverse_cons]
    calc
      _ = avgE (fun x => uniform n (fun xs => f (xs ++ [x]))) :=
        congrArg avgE (funext fun x => ih (fun xs => f (xs ++ [x])))
      _ = _ := (uniform_exchange n _).trans (uniform_snoc n f).symm

private theorem uniform_const_le (n : Nat) (b : ℝ≥0∞) : uniform n (fun _ => b) ≤ b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact avgE_le_of_le fun _ => ih

private theorem uniform_take_le (h n : Nat) (hn : h ≤ n) (f : List E → ℝ≥0∞) :
    uniform n (fun xs => f (xs.take h)) ≤ uniform h f := by
  induction n generalizing h f with
  | zero =>
    obtain rfl : h = 0 := by omega
    exact le_rfl
  | succ n ih =>
    cases h with
    | zero => simpa only [List.take_zero,uniform] using uniform_const_le (n+1) (f [])
    | succ h => exact avgE_mono (fun x => ih h (by omega) (fun xs => f (x::xs)))

private theorem uniform_draw (n : Nat) (f : List E → ℝ≥0∞) (pre : List E) :
    uniform n (fun xs => f (pre ++ xs)) = draw f n pre := by
  induction n generalizing pre with
  | zero => simp [uniform,draw]
  | succ n ih =>
    exact congrArg avgE (funext fun x => by
      simpa only [List.append_assoc,List.singleton_append] using ih (pre ++ [x]))

private theorem expect_cap {α : Type} (p : VerifierProgram α) (S : Strategy)
    (hist : List Ev) (pay : α → List Ev → ℝ≥0∞) (b : ℝ≥0∞)
    (cap : ∀ a h, pay a h ≤ b) : expect S p hist pay ≤ b := by
  induction p generalizing hist with
  | ret a => exact cap _ _
  | fail => exact zero_le
  | sample k ih => exact avgE_le_of_le (fun x => ih x _)
  | read k ih => exact ih _ _
  | grind bits k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [expect,evaluate]
    cases answer hist i ps <;> first | exact zero_le | exact ih _ _

/-- Messages can depend on the complete history in the table sumcheck. Its
challenge coordinates still give this upper bound for any payoff on its return. -/
private theorem sumcheck_marginal (n : Nat) (v : E) (S : Strategy) (hist : List Ev)
    (pay : List E × E → List Ev → ℝ≥0∞) (f : List E → ℝ≥0∞)
    (cap : ∀ pt c h, pt.length = n → pay (pt,c) h ≤ f pt) :
    expect S (sumcheck v 4 (List.replicate n none)) hist pay ≤ uniform n f := by
  induction n generalizing v hist pay f with
  | zero => exact cap [] v hist rfl
  | succ n ih =>
    simp only [List.replicate_succ, sumcheck, VerifierProgram.bind_eq, expect_bind]
    apply expect_cap
    intro message h
    apply avgE_mono
    intro x
    apply ih
    intro pt c h' len
    exact cap (x::pt) c h' (by simp [len])

abbrev EvalRows := List (List E × List E)
private abbrev TableRows := List (Table × Nat × List Form × E)

private theorem terms_points (a b point : List E) (rows : TableRows) (cursor : Nat) (v : E)
    (S : Strategy) (hist : List Ev) (pay : E × EvalRows → List Ev → ℝ≥0∞) (cap : ℝ≥0∞)
    (limit : ∀ res h, res.2.map Prod.fst = rows.map (fun r => point.take r.2.1) → pay res h ≤ cap) :
    expect S (tableTerms a b point rows cursor v) hist pay ≤ cap := by
  induction rows generalizing cursor v hist pay with
  | nil => exact limit _ _ rfl
  | cons r rs ih =>
    obtain ⟨tbl, height, forms, weight⟩ := r
    simp only [tableTerms, VerifierProgram.bind_eq, expect_bind]
    apply expect_cap
    intro values h'
    apply ih
    rintro ⟨value, out⟩ h'' hp
    apply limit
    exact congrArg (List.cons (point.take height)) hp

private theorem max_start (hs : List Nat) (x : Nat) : x ≤ hs.foldl max x := by
  induction hs generalizing x with
  | nil => exact le_rfl
  | cons a t ih => exact (Nat.le_max_left x a).trans (ih _)

private theorem le_rounds {h : Nat} {hs : List Nat} (mem : h ∈ hs) (x : Nat) :
    h ≤ hs.foldl max x := by
  induction hs generalizing x with
  | nil => simp at mem
  | cons a t ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (Nat.le_max_right x h).trans (max_start t _)
    · exact ih tail _

private theorem selected_point (hs : List Nat) (forms : List (List Form)) (eqp pt : List E)
    {h : Nat} (hh : hs[opKeccak]? = some h) (hf : opKeccak < forms.length)
    (out : EvalRows) (points : out.map Prod.fst =
      (tables.zip (hs.zip (forms.zip (tableWeights hs eqp pt)))).map (fun r => pt.take r.2.1)) :
    (out.getD opKeccak ([],[])).1 = pt.take h := by
  obtain ⟨hlt, val⟩ := List.getElem?_eq_some_iff.mp hh
  have ht : opKeccak < tables.length := by decide
  have hw : opKeccak < (tableWeights hs eqp pt).length := by rwa [length_tableWeights]
  have hr : opKeccak < (tables.zip (hs.zip (forms.zip (tableWeights hs eqp pt)))).length := by
    simpa only [List.length_zip, Nat.lt_min] using And.intro ht (And.intro hlt (And.intro hf hw))
  have ho : opKeccak < out.length := by
    have := congrArg List.length points
    simp only [List.length_map] at this
    rwa [this]
  have atIdx := congrArg (fun xs : List (List E) => xs[opKeccak]?) points
  simp only [List.getElem?_map, getElem?_pos out opKeccak ho,
    getElem?_pos (tables.zip (hs.zip (forms.zip (tableWeights hs eqp pt)))) opKeccak hr, Option.map_some, Option.some.injEq, List.getElem_zip,val] at atIdx
  simpa only [List.getD_eq_getElem?_getD,getElem?_pos out opKeccak ho,Option.getD_some] using atIdx

/-- The selected table point is the first h coordinates after reversing all sumcheck draws.
Reads can depend on the complete transcript, and rejection contributes zero. -/
theorem marginal {h : Nat} (layout : Layout) (bus : BusResult)
    (hh : layout.tableLogHeights[opKeccak]? = some h) (hf : opKeccak < bus.forms.length)
    (S : Strategy) (hist : List Ev) (pay : EvalRows → List Ev → ℝ≥0∞) (f : List E → ℝ≥0∞)
    (cap : ∀ evs h', (evs.getD opKeccak ([],[])).1.length = h →
      pay evs h' ≤ f (evs.getD opKeccak ([],[])).1) :
    expect S (tablePhase layout bus) hist pay ≤ uniform h f := by
  let hs := layout.tableLogHeights
  let n := hs.foldl max 0
  have hn : h ≤ n := le_rounds (List.mem_of_getElem? hh) 0
  simp only [tablePhase, VerifierProgram.bind_eq, expect_bind]
  apply expect_cap
  intro _ _
  apply expect_cap
  intro xi h'
  simp only [tableSumcheck, VerifierProgram.bind_eq, expect_bind]
  refine (sumcheck_marginal n _ S h' _ (fun cs => f (cs.reverse.take h)) ?_).trans ?_
  · intro cs claim hist' len
    apply terms_points
    rintro ⟨final, evs⟩ hh' pts
    have origin := selected_point _ _ _ cs.reverse hh hf evs pts
    have len' : (evs.getD opKeccak ([],[])).1.length = h := by
      rw [origin,List.length_take,List.length_reverse,len,Nat.min_eq_left hn]
    by_cases ok : final = claim
    · simp only [VerifierProgram.require,ite_eq_left ok,expect,evaluate]
      exact (cap evs hh' len').trans_eq (congrArg f origin)
    · simp [VerifierProgram.require,ok,expect,evaluate]
  · exact (uniform_reverse n (fun xs => f (xs.take h))).le.trans (uniform_take_le h n hn f)

/-- The selected point and output claims use precisely the table entry and
25 column indices read by the pinned Keccak phase. -/
def instanceClaim (evs : EvalRows) : List E × List E :=
  let (pt, vals) := evs.getD opKeccak ([],[])
  (pt, (List.range 25).map (fun i => vals.getD (keccakOut+i) 0))

/-- Execute steps 4–6 in order and retain the actual public statement with the
returned openings. Earlier and later phases are outside this event. -/
noncomputable def stages (phase : Layout → EvalRows → VerifierProgram Result)
    (layout : Layout) (bus : BusResult) (input : Digest256) :
    VerifierProgram ((List E × List E) × Result) := do
  let evs ← tablePhase layout bus
  let _ ← publicInputPhase layout input
  let r ← phase layout evs
  return (instanceClaim evs,r)

private theorem uniform_affine (h : Nat) (f : List E → ℝ≥0∞) (s b : ℝ≥0∞) :
    uniform h (fun pt => f pt * s + b) ≤ uniform h f * s + b := by
  induction h generalizing f with
  | zero => exact le_rfl
  | succ h ih =>
    refine (avgE_mono (fun x => ih (fun xs => f (x::xs)))).trans ?_
    have hb := avgE_le_of_le (f := fun _ => b) (c := b) fun _ => le_rfl
    change avgE (fun x => uniform h (fun xs => f (x::xs)) * s + b) ≤
      avgE (fun x => uniform h (fun xs => f (x::xs))) * s + b
    unfold avgE at hb ⊢
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_add, mul_assoc]
    exact add_le_add le_rfl hb

/-- Weight the marginal of the live table sumcheck by the conditional Keccak
survival. The 25 reported values may depend on the complete table transcript. -/
theorem stages_with_survival (P : Nat) (col : Nat → K) (layout : Layout) (bus : BusResult)
    (input : Digest256) (hh : layout.tableLogHeights[opKeccak]? = some (P+4))
    (hf : opKeccak < bus.forms.length) (S : Strategy) (hist : List Ev)
    (bad : List E → List E → Prop)
    (discrepancy : ∃ δ : Nat → E, ¬ ZeroOn δ [] (P+4) ∧ ∀ pt ys : List E, pt.length = P+4 →
      ((outClaimsTrueMid (P+4) col pt ys ∧ midAgree (P+4) col pt) ∧ bad pt ys) → ZeroOn δ pt (P+4))
    (charge : ℝ≥0∞)
    (test : ∀ δ : Nat → E, ¬ ZeroOn δ [] (P+4) →
      draw (fun pt => indE (ZeroOn δ pt (P+4))) (P+4) [] ≤ charge)
    (survive escape : ℝ≥0∞) (cap : 1 ≤ survive + escape)
    (middle : ∀ pt ys : List E, pt.length = P+4 → ys.length = 25 →
      ¬ (outClaimsTrueMid (P+4) col pt ys ∧ midAgree (P+4) col pt) → ∀ fresh,
      expect S (verifyKeccak (P+4) pt ys) fresh (fun r _ => indE (openings (P+4) col r)) ≤ escape) :
    expect S (stages keccakPhase layout bus input) hist
      (fun z _ => indE (openings (P+4) col z.2 ∧ bad z.1.1 z.1.2)) ≤
        charge * survive + escape := by
  let h := P+4
  obtain ⟨δ,hn,witness⟩ := discrepancy
  let f := fun pt => indE (ZeroOn δ pt h)
  simp only [stages, VerifierProgram.bind_eq, expect_bind]
  refine (marginal layout bus hh hf S hist _ (fun pt => f pt * survive + escape) ?_).trans ?_
  · intro evs h' len
    apply expect_cap
    intro _ h''
    let pt := (instanceClaim evs).1
    let ys := (instanceClaim evs).2
    have same : keccakPhase layout evs = verifyKeccak h pt ys := by
      simp only [keccakPhase,pt,ys,instanceClaim,List.getD_eq_getElem?_getD,hh,Option.getD_some,h]
    have width : ys.length = 25 := by simp [ys,instanceClaim]
    change expect S (keccakPhase layout evs) h'' (fun r _ =>
      indE (openings h col r ∧ bad pt ys)) ≤ indE (ZeroOn δ pt h) * survive + escape
    rw [same]
    by_cases hz : ZeroOn δ pt h
    · rw [indE_of hz, one_mul]
      exact (expect_cap _ _ _ _ 1 (fun _ _ => indE_le_one _)).trans cap
    · rw [indE_of_not hz, zero_mul, zero_add]
      by_cases hb : bad pt ys
      · simp only [hb, and_true]
        exact middle pt ys len width (fun both => hz (witness pt ys len ⟨both, hb⟩)) h''
      · simp only [hb, and_false, indE_of_not not_false, expect_zero]
        exact zero_le
  · have zeros := uniform_draw h f []
    simp only [List.nil_append] at zeros
    refine (uniform_affine h f survive escape).trans ?_
    rw [zeros]
    exact add_le_add (mul_le_mul_of_nonneg_right (test δ hn) zero_le) le_rfl

theorem stages_with_zero_test (P : Nat) (col : Nat → K) (layout : Layout) (bus : BusResult)
    (input : Digest256) (hh : layout.tableLogHeights[opKeccak]? = some (P+4))
    (hf : opKeccak < bus.forms.length) (S : Strategy) (hist : List Ev)
    (bad : List E → List E → Prop)
    (discrepancy : ∃ δ : Nat → E, ¬ ZeroOn δ [] (P+4) ∧ ∀ pt ys : List E, pt.length = P+4 →
      ((outClaimsTrueMid (P+4) col pt ys ∧ midAgree (P+4) col pt) ∧ bad pt ys) → ZeroOn δ pt (P+4))
    (charge : ℝ≥0∞)
    (test : ∀ δ : Nat → E, ¬ ZeroOn δ [] (P+4) →
      draw (fun pt => indE (ZeroOn δ pt (P+4))) (P+4) [] ≤ charge)
    (opening : InputBudget P col) :
    expect S (stages keccakPhase layout bus input) hist
      (fun z _ => indE (openings (P+4) col z.2 ∧ bad z.1.1 z.1.2)) ≤
        charge + errE (24*(P+4)+938) := by
  simpa only [mul_one] using stages_with_survival P col layout bus input hh hf S hist bad
    discrepancy charge test 1 (errE (24*(P+4)+938)) le_self_add
    (fun pt ys plen width initial fresh =>
      (verifier_budget_with_input P col opening pt ys plen width).probability S fresh initial)

private theorem bad_event (P : Nat) (col : Nat → K) (layout : Layout) (bus : BusResult)
    (input : Digest256) (hh : layout.tableLogHeights[opKeccak]? = some (P+4))
    (hf : opKeccak < bus.forms.length) (S : Strategy) (hist : List Ev)
    (bad : List E → List E → Prop)
    (discrepancy : ∃ δ : Nat → E, ¬ ZeroOn δ [] (P+4) ∧ ∀ pt ys : List E, pt.length = P+4 →
      ((outClaimsTrueMid (P+4) col pt ys ∧ midAgree (P+4) col pt) ∧ bad pt ys) → ZeroOn δ pt (P+4))
    (opening : InputBudget P col := input_budget P col) :
    expect S (stages keccakPhase layout bus input) hist
      (fun z _ => indE (openings (P+4) col z.2 ∧ bad z.1.1 z.1.2)) ≤
        (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  let h := P+4
  refine (stages_with_zero_test P col layout bus input hh hf S hist bad discrepancy (errE h)
    (fun δ hn => zero_test δ h h [] (by simp) hn) opening).trans_eq ?_
  change errE h + errE (24*h+938) = _
  rw [← err_add, show h + (24*h+938) = 25*h+938 by omega]
  simp only [errE, card_E, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, h]

/-- A single interactive execution, from the actual table prover's scalar
messages through the original 24-round reduction, with its terminal column and
slice openings true of the same pre-fixed column. -/
theorem native_equations (P : Nat) (col : Nat → K) (layout : Layout) (bus : BusResult)
    (input : Digest256) (hh : layout.tableLogHeights[opKeccak]? = some (P+4))
    (hf : opKeccak < bus.forms.length) (S : Strategy) (hist : List Ev)
    (opening : InputBudget P col := input_budget P col) :
    expect S (stages keccakPhase layout bus input) hist
      (fun z _ => indE (openings (P+4) col z.2 ∧ ¬ PublicStatement.holds (P+4) col z.1.1 z.1.2)) ≤
        (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 :=
  bad_event P col layout bus input hh hf S hist _ (PublicStatement.statement_discrepancy _ _) opening

/-- A replay of the actual padded message along fixed committed rows has the
wrong digest. The table prover must report the committed output lanes at the
very point produced by the table phase. -/
theorem native_digest (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (layout : Layout) (bus : BusResult)
    (input : Digest256) (hh : layout.tableLogHeights[opKeccak]? = some (P+4))
    (hf : opKeccak < bus.forms.length) (S : Strategy) (hist : List Ev)
    (opening : InputBudget P col := input_budget P col) :
    expect S (stages keccakPhase layout bus input) hist
      (fun z _ => indE (openings (P+4) col z.2 ∧ z.1.2 = reported (P+4) out z.1.1)) ≤
        (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  apply bad_event P col layout bus input hh hf S hist (fun pt ys => ys = reported (P+4) out pt) (opening := opening)
  obtain ⟨δ,hn,atPoint⟩ := fixed_bad_lane (P+4) col out path replay wrong
  refine ⟨δ,hn,?_⟩
  rintro pt _ len ⟨agree,rfl⟩
  exact atPoint pt len agree

/-- Signed-bit KoalaBear⁵ wires on the same table transcript and phase order.
Invalid private scalar encodings contribute zero mass. -/
theorem wire_equations (P : Nat) (col : Nat → K) (layout : Layout) (bus : BusResult)
    (input : Digest256) (hh : layout.tableLogHeights[opKeccak]? = some (P+4))
    (hf : opKeccak < bus.forms.length) (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : (List E × List E) × Result => fun _ =>
      indE (openings (P+4) col z.2 ∧ ¬ PublicStatement.holds (P+4) col z.1.1 z.1.2))
      (stages Substitution.phase layout bus input) hist ≤ (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  refine (SignedVerifier.raw_le W _ _ _).trans ?_
  simpa only [stages,Substitution.phase_eq] using native_equations P col layout bus input hh hf W.decoded hist

/-- The padded-message bound on the same transcript using signed KoalaBear⁵ words. -/
theorem wire_digest (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (layout : Layout) (bus : BusResult)
    (input : Digest256) (hh : layout.tableLogHeights[opKeccak]? = some (P+4))
    (hf : opKeccak < bus.forms.length) (W : SignedVerifier.WireProver) (hist : List Ev) :
    SignedVerifier.rawExpect W (fun z : (List E × List E) × Result => fun _ =>
      indE (openings (P+4) col z.2 ∧ z.1.2 = reported (P+4) out z.1.1))
      (stages Substitution.phase layout bus input) hist ≤ (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  refine (SignedVerifier.raw_le W _ _ _).trans ?_
  simpa only [stages,Substitution.phase_eq] using
    native_digest P col out path replay wrong layout bus input hh hf W.decoded hist

private theorem fold_shape {α β : Type} (xs : List α) (step : β → α → β) (P : β → Prop)
    (stable : ∀ a x, P a → P (step a x)) (a : β) (ha : P a) : P (xs.foldl step a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (stable a x ha)

private theorem side_length (forms : List (List Form)) (side : Nat) (blocks : List BusBlock)
    (l : BusLayout) (fp sw : List E) (beta : E) (pt : List E) (v : E) :
    (accumulateSide forms side blocks l fp sw beta pt v).1.length = forms.length := by
  unfold accumulateSide
  apply fold_shape (P := fun (z : List (List Form) × E) => z.1.length = forms.length)
  · rintro ⟨fs,pad⟩ ⟨selector,block⟩ len
    simpa using len
  · rfl

/-- The preceding bus verifier returns one list of forms per actual table,
independently of prover messages and of the bytecode-checking program. -/
theorem bus_forms (check : List K → List E → E → VerifierProgram Unit) (layout : Layout)
    (S : Strategy) (hist : List Ev) (pay : BusResult → List Ev → ℝ≥0∞) (b : ℝ≥0∞)
    (cap : ∀ bus h', opKeccak < bus.forms.length → pay bus h' ≤ b) :
    expect S (verifyBusBalance check layout) hist pay ≤ b := by
  simp only [verifyBusBalance,VerifierProgram.bind_eq,expect_bind]
  repeat' first | apply cap | apply expect_cap; intro _ _
  simp only [side_length,List.length_map]
  decide

private theorem expect_mono {α : Type} (p : VerifierProgram α) (S : Strategy) (hist : List Ev)
    (u v : α → List Ev → ℝ≥0∞) (le : ∀ a h, u a h ≤ v a h) : expect S p hist u ≤ expect S p hist v := by
  induction p generalizing hist with
  | ret a => exact le _ _
  | fail => exact le_rfl
  | sample k ih => exact avgE_mono (fun x => ih x _)
  | read k ih => exact ih _ _
  | grind bits k ih => exact ih _
  | commit ht w k ih => exact ih _
  | query i ps k ih =>
    simp only [expect,evaluate]
    cases answer hist i ps <;> first | exact le_rfl | exact ih _ _

abbrev Observations := (List E × List E) × Result

/-- Steps 4–7, retaining the incoming statement and the Keccak opening claims
only after the upstream ring-switching and stacked-opening verifier returns. -/
noncomputable def completed (phase : Layout → EvalRows → VerifierProgram Result)
    (layout : Layout) (rate : Nat) (ood : StackClaim) (bus : BusResult) (input : Digest256) :
    VerifierProgram Observations := do
  let evs ← tablePhase layout bus
  let pub ← publicInputPhase layout input
  let r ← phase layout evs
  let claims := bus.claims ++ tableColumnClaims evs ++ pub ++ r.1
  let (target,weight) ← ringSwitch r.2.1 r.2.2
  verifyStackedOpening layout.stackLog rate
    (ringSwitchClaim layout target weight :: claims.filterMap (·.onStack layout) ++ [ood])
  return (instanceClaim evs,r)

/-- Observe the announced Keccak height and statement on the actual successful
execution. Reads, opening queries, sampling order and rejection are preserved. -/
noncomputable def observedExecution (phase : Layout → EvalRows → VerifierProgram Result)
    (check : List K → List E → E → VerifierProgram Unit) (bytecode : List K) (input : Digest256) :
    VerifierProgram (Option Nat × Observations) := do
  let (layout,rate) ← readAnnouncedSizes bytecode
  commitStack layout.stackLog rate
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance check layout
  let z ← completed phase layout rate ood bus input
  return (layout.tableLogHeights[opKeccak]?,z)

private theorem bind_unit (p : VerifierProgram Unit) : p.bind (fun _ => .ret ()) = p := by
  have same : (fun _ : Unit => (.ret () : VerifierProgram Unit)) = VerifierProgram.ret := by
    funext u
    cases u
    rfl
  rw [same,VerifierProgram.bind_ret]

/-- Erasing the observations gives the upstream program itself, before
choosing any strategy, interpreter, transcript or initial state. -/
theorem forget_eq (check : List K → List E → E → VerifierProgram Unit) (code : List K)
    (input : Digest256) : (observedExecution Substitution.phase check code input).bind
      (fun _ => .ret ()) = verifyExecution check code input := by
  simp only [observedExecution,completed,verifyExecution,Substitution.phase_eq,VerifierProgram.bind_eq,
    VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind,bind_unit]

private theorem completed_le (layout : Layout) (rate : Nat) (ood : StackClaim) (bus : BusResult)
    (input : Digest256) (S : Strategy) (hist : List Ev) (pay : Observations → ℝ≥0∞) :
    expect S (completed keccakPhase layout rate ood bus input) hist (fun z _ => pay z) ≤
    expect S (stages keccakPhase layout bus input) hist (fun z _ => pay z) := by
  simp only [completed,stages,VerifierProgram.bind_eq,expect_bind]
  apply expect_mono; intro evs h'
  apply expect_mono; intro pub h''
  apply expect_mono; intro r hist'
  apply expect_cap; intro rw later
  apply expect_cap; intro done finalHist
  exact le_rfl

theorem execution_bound (P : Nat) (event : Observations → Prop)
    (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256)
    (W : SignedVerifier.WireProver) (hist : List Ev) (b : ℝ≥0∞)
    (bound : ∀ (layout : Layout) (bus : BusResult), layout.tableLogHeights[opKeccak]? = some (P+4) →
      opKeccak < bus.forms.length → ∀ fresh, expect W.decoded (stages keccakPhase layout bus input)
        fresh (fun z _ => indE (event z)) ≤ b) :
    SignedVerifier.rawExpect W (fun z : Option Nat × Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ event z.2)) (observedExecution Substitution.phase check code input) hist ≤ b := by
  refine (SignedVerifier.raw_le W _ _ _).trans ?_
  simp only [observedExecution,VerifierProgram.bind_eq,expect_bind]
  apply expect_cap
  rintro ⟨layout,rate⟩ h'
  apply expect_cap; intro _ h''
  apply expect_cap; intro ood next
  apply bus_forms; intro bus fresh hf
  by_cases hh : layout.tableLogHeights[opKeccak]? = some (P+4)
  · change expect W.decoded (completed Substitution.phase layout rate ood bus input) fresh
      (fun z _ => indE (layout.tableLogHeights[opKeccak]? = some (P+4) ∧ _)) ≤ _
    have same : Substitution.phase = keccakPhase := funext fun l => funext (Substitution.phase_eq l)
    rw [same]
    simp only [hh,true_and]
    exact (completed_le layout rate ood bus input W.decoded fresh (fun z => indE (event z))).trans
      (bound layout bus hh hf fresh)
  · refine (expect_cap _ _ _ _ 0 ?_).trans zero_le
    intro z h
    exact (indE_of_not (fun yes => hh yes.1)).le

/-- Joint probability that the complete execution returns at the given height
with truthful openings while at least one of the two Annex C equations fails. -/
theorem execution_equations (P : Nat) (col : Nat → K)
    (check : List K → List E → E → VerifierProgram Unit) (code : List K) (input : Digest256)
    (W : SignedVerifier.WireProver) (hist : List Ev)
    (opening : InputBudget P col := input_budget P col) :
    SignedVerifier.rawExpect W (fun z : Option Nat × Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) col z.2.2 ∧
        ¬ PublicStatement.holds (P+4) col z.2.1.1 z.2.1.2))
      (observedExecution Substitution.phase check code input) hist ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 :=
  execution_bound P (fun z => openings (P+4) col z.2 ∧ ¬ PublicStatement.holds (P+4) col z.1.1 z.1.2)
    check code input W hist _ (fun layout bus hh hf fresh =>
      native_equations P col layout bus input hh hf W.decoded fresh opening)

/-- Fix a table with a padded path that yields a wrong digest. Bound the joint
probability that the original execution returns at the given height with truthful
openings and the fixed output table’s evaluations. The prover selects the sizes. -/
theorem execution_digest (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (check : List K → List E → E → VerifierProgram Unit)
    (code : List K) (input : Digest256) (W : SignedVerifier.WireProver) (hist : List Ev)
    (opening : InputBudget P col := input_budget P col) :
    SignedVerifier.rawExpect W (fun z : Option Nat × Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) col z.2.2 ∧ z.2.1.2 = reported (P+4) out z.2.1.1))
      (observedExecution Substitution.phase check code input) hist ≤
      (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 :=
  execution_bound P (fun z => openings (P+4) col z.2 ∧ z.1.2 = reported (P+4) out z.1.1)
    check code input W hist _ (fun layout bus hh hf fresh =>
      native_digest P col out path replay wrong layout bus input hh hf W.decoded fresh opening)

end AnnexC.TablePoint
