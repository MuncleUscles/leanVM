import NativeOpeningTables
import InteractiveBudget

namespace AnnexC.OpeningStrategy

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open NativeOpeningTrace

/-- Rational expectation on the upstream program. Each scalar read sees the actual
sequence of prior verifier events. Only a fresh sample averages over the field. -/
noncomputable def evaluate {α : Type} (S : Strategy) (pay : α → List Ev → ℚ) :
    VerifierProgram α → List Ev → ℚ
  | .ret a, h => pay a h
  | .fail, _ => 0
  | .read k, h => evaluate S pay (k (S.msg h)) (h ++ [.read (S.msg h)])
  | .sample k, h => (∑ r : E, evaluate S pay (k r) (h ++ [.sample r])) / Fintype.card E
  | .grind n k, h => evaluate S pay k (h ++ [.grind n])
  | .commit ht w k, h => evaluate S pay k (h ++ [.commit ht w (S.word h)])
  | .query i ps k, h => match answer h i ps with
    | none => 0
    | some rows => evaluate S pay (k rows) (h ++ [.query rows])

theorem evaluate_bind {α β : Type} (S : Strategy) (p : VerifierProgram α)
    (k : α → VerifierProgram β) (pay : β → List Ev → ℚ) (h : List Ev) :
    evaluate S pay (p.bind k) h = evaluate S (fun a h' => evaluate S pay (k a) h') p h := by
  induction p generalizing h with
  | ret | fail => rfl
  | read _ ih => exact ih _ _
  | sample _ ih => unfold VerifierProgram.bind evaluate; simp only [ih]
  | grind _ _ ih | commit _ _ _ ih => exact ih _
  | query _ _ _ ih =>
    simp only [VerifierProgram.bind,evaluate]
    split <;> first | rfl | exact ih _ _

def packet (S : Strategy) (h : List Ev) : E × E :=
  (S.msg h, S.msg (h ++ [.read (S.msg h)]))

def step (S : Strategy) (h : List Ev) (r : E) : List Ev :=
  let m := packet S h
  ((h ++ [.read m.1]) ++ [.read m.2]) ++ [.sample r]

def history (S : Strategy) (h : List Ev) (p : List E) : List Ev := p.foldl (step S) h

def messages (S : Strategy) (h : List Ev) : Messages := fun p _ => packet S (history S h p)

private theorem next (S : Strategy) (h : List Ev) (p : List E) (r : E) :
    history S h (p++[r]) = step S (history S h p) r := by simp [history]

private theorem rounds (S : Strategy) (h : List Ev) (n : Nat) (past : List E) (v : E)
    (pay : List E × E → List Ev → ℚ) :
    evaluate S pay (sumcheck v 3 (List.replicate n none)) (history S h past) =
      uniformTapes n (fun coins => pay (coins,(transcript (messages S h) past v coins).2)
        (history S h (past++coins))) := by
  induction n generalizing past v pay with
  | zero => simp [sumcheck,evaluate,uniformTapes,transcript,VerifierProgram.pure_eq]
  | succ n ih =>
    let m := packet S (history S h past)
    let advance := fun r => OpeningSumcheck.packetEval m v r
    change ((∑ r : E, evaluate S pay
      ((sumcheck (polyEval [m.1,v + sumE [m.2],m.2] r) 3 (List.replicate n none)).bind
        (fun z => VerifierProgram.ret (r::z.1,z.2))) (step S (history S h past) r)) /
          Fintype.card E) = _
    have val (r : E) : polyEval [m.1,v + sumE [m.2],m.2] r = advance r := by
      simp only [sumE,List.foldl_cons,List.foldl_nil,zero_add]
      rfl
    simp only [uniformTapes]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    rw [val,←next,evaluate_bind,ih]
    simp only [evaluate,transcript,messages,advance,m,List.append_assoc,List.singleton_append]

def reads (S : Strategy) : Nat → List Ev → List E
  | 0, _ => []
  | n+1, h => S.msg h :: reads S n (h ++ [.read (S.msg h)])

private theorem reads_length (S : Strategy) (n : Nat) (h : List Ev) : (reads S n h).length = n := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => simp only [reads,List.length_cons,ih]

private theorem read_values (S : Strategy) (n : Nat) (h : List Ev) (pay : List E → ℚ) :
    evaluate S (fun xs _ => pay xs) (VerifierProgram.readScalars n) h = pay (reads S n h) := by
  induction n generalizing h pay with
  | zero => rfl
  | succ n ih =>
    change evaluate S _ ((VerifierProgram.readScalars n).bind
      (fun xs => .ret (S.msg h::xs))) (h++[.read (S.msg h)]) = _
    rw [evaluate_bind]
    exact ih _ (fun xs => pay (S.msg h::xs))


private theorem splitTapes (a b : Nat) (pay : List E → ℚ) :
    uniformTapes (a+b) pay = uniformTapes a (fun lo =>
      uniformTapes b (fun hi => pay (lo++hi))) := by
  induction a generalizing pay with
  | zero => simp [uniformTapes]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [uniformTapes,ih,List.cons_append]

private theorem congrTapes (n : Nat) (f g : List E → ℚ)
    (same : ∀ p : List E, p.length=n → f p=g p) : uniformTapes n f = uniformTapes n g := by
  induction n generalizing f g with
  | zero => exact same [] rfl
  | succ n ih =>
    unfold uniformTapes
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact ih _ _ (fun tail len => same (x::tail) (by simp [len]))

def responses (S : Strategy) (h : List Ev) (p : List E) (i : Fin 64) : E :=
  (reads S 64 (history S h p)).getD i 0

private theorem as_list (S : Strategy) (h : List Ev) (p : List E) :
    List.ofFn (responses S h p) = reads S 64 (history S h p) := by
  apply List.ext_getElem (by simp [reads_length])
  intro i hi hj
  simp only [List.getElem_ofFn,responses,List.getD_eq_getElem _ _ hj]

open scoped Classical in
noncomputable def truthful (P : Nat) (col : Nat → K)
    (r : List ColumnClaim × List E × List E) : ℚ :=
  if slicesTrue (P+4) col r.2.1 r.2.2 then 1 else 0

private theorem guard (S : Strategy) (h : List Ev) (test : Prop) [Decidable test] (v : ℚ) :
    evaluate S (fun _ _ => v) (VerifierProgram.require test) h = if test then v else 0 := by
  by_cases ok : test <;> simp [VerifierProgram.require,ok,evaluate]

/-- Every upstream history-dependent strategy induces the measured ten-draw
experiment. Both choices of coefficients see all previous events and the second
choice sees the first read. Each terminal response also sees the preceding ones. -/
theorem experiment (S : Strategy) (h : List Ev) (P : Nat) (col : Nat → K)
    (c : KeccakClaim) (out : List ColumnClaim) :
    evaluate S (fun r _ => truthful P col r) (inputTail (P+4) c out) h =
      uniformTapes 10 (nativePay (messages S h) P col c out (responses S h)) := by
  classical
  rw [show 10 = 4+6 by decide, splitTapes]
  simp only [inputTail,VerifierProgram.bind_eq,VerifierProgram.pure_eq,evaluate_bind]
  rw [show h = history S h [] from rfl,rounds S h]
  apply congrTapes
  intro lo hlo
  simp only [List.nil_append,keccakOpen_eq,VerifierProgram.bind_eq,evaluate_bind,evaluate,
    qkeccakSlotBits_eq]
  rw [rounds S h]
  apply congrTapes
  intro slot hslot
  let M := messages S h
  let p := lo++slot
  let xs := reads S 64 (history S h p)
  let a := transcript M [] c.value lo
  let b := transcript M lo a.2 slot
  let weights := (foldAll slot (keccakSlotWeights (P+4) c 0 keccakSegments)).headD []
  let pt := lo ++ c.point.take P ++ slot
  let test := multilinearEval c.mu lo * dot weights xs = b.2
  have sliceLen : xs.length=64 := reads_length ..
  have take : p.take 4 = lo := by simp [p,←hlo]
  have drop : p.drop 4 = slot := by simp [p,←hlo]
  simp only [guard,Nat.add_sub_cancel]
  rw [read_values]
  change (if test then truthful P col (out,pt,xs) else 0) = nativePay M P col c out (responses S h) p
  have run := input_result M (P+4) c out lo slot xs hlo hslot sliceLen []
  simp only [Nat.add_sub_cancel,List.append_nil] at run
  have dec := AnnexCTranscript.decode_opening_iff (multilinearEval c.mu lo) weights b.2 (xs.map some) [] xs
  simp only [List.append_nil,sliceLen,true_and] at dec
  simp only [nativePay,take,drop,as_list]
  change _ = if (inputTail (P+4) c out).after (a.1++(b.1++xs.map Ev.read)) =
      some (.ret (out,pt,xs)) ∧ slicesTrue (P+4) col pt xs then 1 else 0
  rw [run]
  simp only [Option.some.injEq]
  change (if test then truthful P col (out,pt,xs) else 0) = if
    (if AnnexCTranscript.decodeOpening (multilinearEval c.mu lo) weights b.2 (xs.map some) = some (xs,[])
      then VerifierProgram.ret (out,pt,xs) else VerifierProgram.fail) = .ret (out,pt,xs)
      ∧ slicesTrue (P+4) col pt xs then 1 else 0
  by_cases ok : test
  · have yes := dec.mpr ok
    simp only [ite_eq_left yes,ite_eq_left ok,eq_self,true_and,truthful]
  · have no := fun contra => ok (dec.mp contra)
    simp only [ite_eq_right no,ite_eq_right ok,reduceCtorEq,false_and,ite_false]

/-- Exact rational bound for the pinned program from any prior verifier
history, using the fixed-table result and the upstream prover strategy type. -/
theorem soundness (S : Strategy) (h : List Ev) (P : Nat) (col : Nat → K)
    (c : KeccakClaim) (shape : ClaimShape P c) (out : List ColumnClaim)
    (bad : ¬ ClaimTrue (statesAt (P+4) col 12) P c) :
    evaluate S (fun r _ => truthful P col r) (inputTail (P+4) c out) h ≤ (20:ℚ)/2^128 := by
  rw [experiment]
  exact NativeOpeningTables.native_return_bound P col c shape _ out _ bad


open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open scoped ENNReal

private theorem nonnegative {α : Type} (S : Strategy) (p : VerifierProgram α) (h : List Ev)
    (pay : α → List Ev → ℚ) (pos : ∀ a h, 0 ≤ pay a h) : 0 ≤ evaluate S pay p h := by
  induction p generalizing h with
  | ret a => exact pos a h
  | fail => rfl
  | read _ ih => exact ih _ _
  | sample _ ih => exact div_nonneg (Finset.sum_nonneg fun r _ => ih r _) (by positivity)
  | grind _ _ ih | commit _ _ _ ih => exact ih _
  | query _ _ _ ih =>
    simp only [evaluate]
    split <;> first | exact le_rfl | exact ih _ _

private theorem real_expect {α : Type} (S : Strategy) (p : VerifierProgram α) (h : List Ev)
    (pay : α → List Ev → ℚ) (pos : ∀ a h, 0 ≤ pay a h) :
    Interactive.expect S p h (fun a hist => ENNReal.ofReal (pay a hist : ℝ)) =
      ENNReal.ofReal (evaluate S pay p h : ℝ) := by
  induction p generalizing h with
  | ret a => rfl
  | fail => simp [Interactive.expect,Interactive.evaluate,evaluate]
  | read _ ih => exact ih _ _
  | sample k ih =>
    simp only [Interactive.expect,Interactive.evaluate,evaluate,avgE] at *
    simp only [ih,Rat.cast_div,Rat.cast_sum,Rat.cast_natCast,ENNReal.ofReal_div_of_pos
      (show (0:ℝ) < Fintype.card E by exact_mod_cast Fintype.card_pos),ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_sum_of_nonneg fun r _ => by exact_mod_cast nonnegative S (k r) _ pay pos,
      div_eq_mul_inv,mul_comm]
  | grind _ _ ih | commit _ _ _ ih => exact ih _
  | query i ps k ih =>
    cases seen : answer h i ps with
    | none => simp [Interactive.expect,Interactive.evaluate,evaluate,seen]
    | some rows =>
      simpa only [Interactive.expect,Interactive.evaluate,evaluate,seen] using ih rows (h ++ [.query rows])

/-- At the upstream expected-payoff type used by the full execution proof,
the adaptive strategy can start with an arbitrary prefix of native events. -/
theorem expected_bound (S : Strategy) (h : List Ev) (P : Nat) (col : Nat → K)
    (c : KeccakClaim) (shape : ClaimShape P c) (out : List ColumnClaim)
    (bad : ¬ ClaimTrue (statesAt (P+4) col 12) P c) :
    Interactive.expect S (inputTail (P+4) c out) h
      (fun r _ => indE (slicesTrue (P+4) col r.2.1 r.2.2)) ≤ errE 20 := by
  classical
  let pay := fun r (_ : List Ev) => truthful P col r
  have pos : ∀ a h, 0 ≤ pay a h := by
    intro a h; simp only [pay,truthful]; split <;> norm_num
  have bridge := real_expect S (inputTail (P+4) c out) h pay pos
  have indicator (r : List ColumnClaim × List E × List E) (h' : List Ev) :
      ENNReal.ofReal (pay r h' : ℝ) = indE (slicesTrue (P+4) col r.2.1 r.2.2) := by
    by_cases ok : slicesTrue (P+4) col r.2.1 r.2.2 <;> simp [pay,truthful,indE,ok]
  simp only [indicator] at bridge
  rw [bridge]
  have ratBound : evaluate S pay (inputTail (P+4) c out) h ≤ (20:ℚ)/2^128 :=
    soundness S h P col c shape out bad
  have realBound := (Rat.cast_le (K := ℝ)).mpr ratBound
  push_cast at realBound
  have result := ENNReal.ofReal_le_ofReal realBound
  rw [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ)<2^128),
    ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)] at result
  simpa only [errE,card_E,Nat.cast_ofNat,Nat.cast_pow,ENNReal.ofReal_ofNat,div_eq_mul_inv] using result


private theorem shift {α : Type} (S : Strategy) (p : VerifierProgram α) (h : List Ev)
    (f g : α → List Ev → ℝ≥0∞) (b : ℝ≥0∞) (pt : ∀ a h', f a h' ≤ g a h' + b) :
    Interactive.expect S p h f ≤ Interactive.expect S p h g + b := by
  induction p generalizing h with
  | ret a => exact pt a h
  | fail => exact zero_le
  | read _ ih => exact ih _ _
  | grind _ _ ih | commit _ _ _ ih => exact ih _
  | query i ps k ih =>
    simp only [Interactive.expect,Interactive.evaluate]
    cases answer h i ps <;> first | exact zero_le | exact ih _ _
  | sample k ih =>
    let v := fun r => Interactive.expect S (k r) (h ++ [.sample r]) g
    change avgE (fun r => Interactive.expect S (k r) (h ++ [Ev.sample r]) f) ≤ avgE v + b
    apply (avgE_mono (fun r => ih r (h ++ [Ev.sample r]))).trans
    change avgE (fun r => v r + b) ≤ avgE v + b
    have hc := avgE_le_of_le (f := fun _ => b) (c := b) fun _ => le_rfl
    unfold avgE at hc ⊢
    rw [Finset.sum_add_distrib,mul_add]
    exact add_le_add le_rfl hc

/-- Continuations in the full native verifier may inspect the entire history
and may still accept from a false opening with probability at most b. -/
theorem input_budget (P : Nat) (col : Nat → K) (c : KeccakClaim) (shape : ClaimShape P c)
    (out : List ColumnClaim) :
    Interactive.Budget (inputTail (P+4) c out) (ClaimTrue (statesAt (P+4) col 12) P c)
      (fun r => r.1=out) (fun r => slicesTrue (P+4) col r.2.1 r.2.2) 20 := by
  intro S h pay b cap hcap limit
  let prog := inputTail (P+4) c out
  have restore : prog.bind (fun r => .ret (out,r.2)) = prog := by
    simp only [prog,inputTail,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
      VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
  have project : Interactive.expect S prog h pay =
      Interactive.expect S prog h (fun r h' => pay (out,r.2) h') := by
    conv_lhs => rw [←restore]
    rw [Interactive.expect_bind]
    rfl
  change Interactive.expect S prog h pay ≤ cap ∧ _
  rw [project]
  constructor
  · have bound := shift S prog h (fun r h' => pay (out,r.2) h') (fun _ _ => 0) cap
      (fun r h' => by simpa using (limit (out,r.2) h' rfl).1)
    simpa only [Interactive.expect_zero,zero_add] using bound
  · intro bad
    have esc := expected_bound S h P col c shape out bad
    have bound := shift S prog h (fun r h' => pay (out,r.2) h')
      (fun r _ => indE (slicesTrue (P+4) col r.2.1 r.2.2)) b (by
        intro r h'
        by_cases ok : slicesTrue (P+4) col r.2.1 r.2.2
        · rw [indE_of ok]
          exact ((limit (out,r.2) h' rfl).1.trans hcap).trans le_self_add
        · rw [indE_of_not ok,zero_add]
          exact (limit (out,r.2) h' rfl).2 ok)
    exact bound.trans (add_le_add esc le_rfl)

end AnnexC.OpeningStrategy
