import NativeProverTableSurvival
import NativeLayerSurvival
import NativePackingWeight

/-! Composition of the submitted stable prover-table bound with adaptive histories of the
pinned verifier. The sender chooses its second scalar after the first scalar read. -/
namespace AnnexC.RowComposition

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open AnnexC.Interactive AnnexC.NativeProverTableSurvival
open scoped ENNReal

private def reads (S : Strategy) (h : List Ev) : E × E :=
  (S.msg h, S.msg (h ++ [.read (S.msg h)]))

private def extend (S : Strategy) (h : List Ev) (x : E) : List Ev :=
  let p := reads S h
  h ++ [.read p.1, .read p.2, .sample x]

private def sender (S : Strategy) (h : List Ev) : NativeSumcheck.Strategy :=
  fun xs => reads S (xs.foldl (extend S) h)

/-- Equality of distributions for the native program, including the complete history seen
by its continuation. The tape is in chronological order. -/
theorem expect_tape (S : Strategy) (h : List Ev) (ws past : List E) (v : E)
    (pay : List E × E → List Ev → ℝ≥0∞) :
    expect S (sumcheck v 3 (ws.map some)) (past.foldl (extend S) h) pay =
    NativeSumcheck.tapes ws.length (fun xs => pay
      (xs, NativeSumcheck.finalValue (sender S h) ws past v xs)
      (xs.foldl (extend S) (past.foldl (extend S) h))) := by
  induction ws generalizing v past pay with
  | nil => rfl
  | cons a ws ih =>
    let hist := past.foldl (extend S) h
    let next := fun x => polyEval (NativeSumcheck.message a v (reads S hist)) x
    change avgE (fun x => expect S ((sumcheck (next x) 3 (ws.map some)).bind
      (fun r => .ret (x :: r.1, r.2))) _ pay) = avgE _
    apply congrArg avgE
    funext x
    rw [expect_bind]
    have eq : (past ++ [x]).foldl (extend S) h = extend S hist x := by simp [hist]
    change expect S (sumcheck (next x) 3 (ws.map some)) (((hist ++ [.read (S.msg hist)]) ++
      [.read (reads S hist).2]) ++ [.sample x]) (fun r t => pay (x::r.1,r.2) t) = _
    simp only [List.append_assoc, List.singleton_append]
    change expect S _ (extend S hist x) _ = _
    rw [← eq, ih]
    simp only [eq, NativeSumcheck.finalValue, List.foldl_cons]
    rfl

private theorem average_nonneg (n : Nat) (f : List E → ℚ) (hf : ∀ xs, 0 ≤ f xs) :
    0 ≤ tapeAverage n f := by
  induction n generalizing f with
  | zero => exact hf []
  | succ n ih => rw [tapeAverage_succ]; exact div_nonneg (Finset.sum_nonneg fun x _ => ih _ fun xs => hf (x::xs)) (by positivity)

private theorem average_real (n : Nat) (f : List E → ℚ) (hf : ∀ xs, 0 ≤ f xs) :
    NativeSumcheck.tapes n (fun xs => ENNReal.ofReal (f xs : ℝ)) = ENNReal.ofReal (tapeAverage n f : ℝ) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [NativeSumcheck.tapes, tapeAverage_succ, avgE, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast,
      ENNReal.ofReal_div_of_pos (show (0:ℝ) < Fintype.card E by exact_mod_cast Fintype.card_pos),
      ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => by
      exact_mod_cast average_nonneg n (fun xs => f (x::xs)) (fun xs => hf (x::xs))]
    rw [div_eq_mul_inv, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun x _ => ih _ fun xs => hf (x::xs)

private theorem congr_tape (n : Nat) (f g : List E → ℝ≥0∞)
    (pointwise : ∀ xs, xs.length = n → f xs = g xs) :
    NativeSumcheck.tapes n f = NativeSumcheck.tapes n g := by
  induction n generalizing f g with
  | zero => exact pointwise [] rfl
  | succ n ih =>
    exact congrArg avgE (funext fun x => ih _ _ (fun xs len => pointwise (x::xs) (by simp [len])))

theorem normalized_native (T : States) (P : Nat) (s : E) (w xs : List E) :
    normalizedAt T P s w xs * (kappaAt s)^2 = gt T P s w xs := by
  have hk : kappaAt s ≠ 0 := by rw [← kappa_eq]; exact NativePackingWeight.weight_sum_ne_zero s
  rw [normalizedAt,gt,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  field_simp

/-- At every adaptive verifier history the native endpoint has exactly the probability
measured by the signed bundle's tape experiment. No assumption on incoming equality weights. -/
theorem pack_probability (T : States) (P : Nat) (s : E) (w old : List E)
    (S : Strategy) (h : List Ev) (c : E) :
    expect S (sumcheck c 3 (old.map some)) h (fun r _ => indE (r.2 = gt T P s w r.1)) =
      ENNReal.ofReal (returned T P s w old (sender S h) c : ℝ) := by
  classical
  let hit := fun xs => ∃ v : E, (sumcheck c 3 (old.map some)).after
    (NativeSumcheck.events (sender S h) [] xs) = some (.ret (xs,v)) ∧ v/(kappaAt s)^2 = normalizedAt T P s w xs
  let f := fun xs => if hit xs then (1:ℚ) else 0
  have hk : kappaAt s ≠ 0 := by rw [← kappa_eq]; exact NativePackingWeight.weight_sum_ne_zero s
  have avg := average_real old.length f (by intro xs; dsimp [f]; split <;> norm_num)
  rw [← show ([] : List E).foldl (extend S) h = h from rfl, expect_tape]
  apply (congr_tape old.length _ (fun xs => ENNReal.ofReal (f xs : ℝ)) ?_).trans
  · exact avg
  · intro xs hx
    dsimp only [f,hit]
    rw [NativeSumcheck.native_return _ _ _ _ _ hx]
    simp only [Option.some.injEq, VerifierProgram.ret.injEq, Prod.mk.injEq, true_and,
      eq_self, exists_eq_left', div_eq_iff (pow_ne_zero _ hk), normalized_native]
    split <;> simp_all [indE]

/-- Compressed pack rounds, with a fully adaptive two-read native sender. -/
theorem pack_bound (T : States) (P : Nat) (s : E) (w old : List E) (len : old.length = P+1)
    (S : Strategy) (h : List Ev) (c : E) (bad : c ≠ (Gpoly T P old w).eval s) :
    expect S (sumcheck c 3 (old.map some)) h (fun r _ => indE (r.2 = gt T P s w r.1)) ≤
      ENNReal.ofReal ((1 - (1-2/(2 : ℚ)^128)^(P+1) : ℚ) : ℝ) := by
  rw [pack_probability]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast verifier_pack_rounds T P s w old len (sender S h) c bad)

open AnnexC.LayerSurvival AnnexC.LayerBound AnnexC.VerifierBound

private noncomputable abbrev fixed (n : Nat) (h : n ≤ 46 := by decide) :=
  counted n (by rw [card_E]; omega)

private theorem repeated_two (n : Nat) :
    ENNReal.ofReal ((1 - (1-2/(2 : ℚ)^128)^n : ℚ) : ℝ) = ((fixed 2).repeat n).escape := by
  rw [Rate.closed, Rate.repeat_survive, counted_survival]
  push_cast
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1-2/2^128)]
  congr 2
  rw [show (1-2/2^128:ℝ) = ((2^128-2 : Nat) : ℝ) / (2:ℝ)^128 by norm_num,
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
  norm_num [avoid]

private theorem zero_tape (n : Nat) : NativeSumcheck.tapes n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [NativeSumcheck.tapes, ih, avgE]

/-- The exact endpoint and the shape used by the next position sumcheck, including
a fixed proposition carried from the preceding opening. -/
theorem pack_stage (T : States) (P : Nat) (s : E) (w old : List E) (len : old.length = P+1)
    (c : E) (R : Prop) :
    Stage (keccakPackRounds old c) (c = (Gpoly T P old w).eval s ∧ R)
      (fun r => r.2.length = P+1) (fun r => r.1 = gt T P s w r.2 ∧ R) ((fixed 2).repeat (P+1)) := by
  intro S h bad
  have swap : keccakPackRounds old c = (sumcheck c 3 (old.map some)).bind
      (fun r => .ret (r.2,r.1)) := by
    rw [sumcheck_eq_keccakPackRounds, VerifierProgram.bind_assoc]
    exact (VerifierProgram.bind_ret _).symm
  rw [swap,expect_bind]
  by_cases live : R
  · have hb := pack_bound T P s w old len S h c (fun hc => bad ⟨hc,live⟩)
    rw [repeated_two] at hb
    apply le_trans (le_of_eq ?_) hb
    change expect S (sumcheck c 3 (old.map some)) h
      (fun r _ => indE (r.1.length = P+1 → r.2 = gt T P s w r.1 ∧ R)) = _
    rw [← show ([] : List E).foldl (extend S) h = h from rfl, expect_tape, expect_tape]
    apply congr_tape
    intro xs hx
    simp [hx.trans len, live]
  · change expect S (sumcheck c 3 (old.map some)) h
      (fun r _ => indE (r.1.length = P+1 → r.2 = gt T P s w r.1 ∧ R)) ≤ _
    rw [← show ([] : List E).foldl (extend S) h = h from rfl, expect_tape]
    apply le_trans (le_of_eq (congr_tape old.length _ (fun _ => 0) ?_)) (by rw [zero_tape]; exact zero_le)
    intro xs hx
    exact indE_of_not (fun z => live (z (hx.trans len)).2)

private theorem deterministic_bind {α β : Type} {p : VerifierProgram α} {f : α → VerifierProgram β}
    {A : Prop} {shape valid : α → Prop} {out good : β → Prop} {b : Rate}
    (first : Budget p A shape valid 0) (rest : ∀ x, shape x → Stage (f x) (valid x) out good b) :
    Stage (p.bind f) A out good b := by
  have combined := (of_budget first (Nat.zero_le _)).bind rest
  intro S h bad
  simpa only [Rate.next, counted, errE, Nat.cast_zero, zero_mul, zero_add] using combined S h bad

/-- Keeping the degree-46 packing challenge, each transmitted quadratic and the
remaining position and batch tests in their verifier order. -/
noncomputable def layerRate (P : Nat) : Rate :=
  (fixed 46).next (((fixed 2).repeat (P+1)).next (fixed 35))

theorem layer (T : States) (step P : Nat) (claim : KeccakClaim) (hs : ClaimShape P claim) (R : Prop) :
    Stage (verifyKeccakLayer (P+4) step claim) (ClaimTrue (afterRound T step) P claim ∧ R)
      (ClaimShape P) (fun c => ClaimTrue T P c ∧ R) (layerRate P) := by
  rw [verifyKeccakLayer_eq, layerProg]
  apply deterministic_bind ((budget_readN _ productBits).carry R)
  intro product hp
  let G := Gpoly T P claim.point claim.weights
  let good := ∀ i < 47, product.getD i 0 = G.coeff i
  apply deterministic_bind ((budget_require _ (fun check (hg : good) => product_check T step P claim hs product hg check)).carry R)
  intro _ _
  apply deterministic_bind ((budget_grind _ good).carry R)
  intro _ _
  apply (of_budget ((budget_sample _ 46 (s_escape hp (natDegree_Gpoly _ _ _ _))).carry R) _).bind
  intro s _
  apply (pack_stage T P s claim.weights claim.point hs.2.1 _ R).bind
  intro res hr
  exact of_budget ((after_pack_budget T P claim hs s res hr).carry R) _

end AnnexC.RowComposition
