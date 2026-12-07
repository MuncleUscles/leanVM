import NativeOpeningSumcheck

namespace AnnexC.NativeOpeningTrace

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open AnnexC.OpeningSumcheck

abbrev Messages := List E → E → E × E

/-- At each round the prover sends two coefficients before the challenge.
Only earlier challenges and the incoming value are available to the message. -/
def transcript (M : Messages) : List E → E → List E → List Ev × E
  | _, v, [] => ([],v)
  | past, v, r::rs =>
    let packet := M past v
    let tail := transcript M (past++[r]) (packetEval packet v r) rs
    (.read packet.1 :: .read packet.2 :: .sample r :: tail.1,tail.2)

/-- The native continuation after every plain round agrees exactly with the
compressed polynomial evaluator used in the ten-round bound. -/
theorem sumcheck_return (M : Messages) (coins : List E) (past : List E) (v : E) :
    (sumcheck v 3 (List.replicate coins.length none)).after (transcript M past v coins).1 =
      some (.ret (coins,(transcript M past v coins).2)) := by
  induction coins generalizing past v with
  | nil => rfl
  | cons r rs ih =>
    let pkt := M past v
    let next := packetEval pkt v r
    let prepend := fun res : List E × E => VerifierProgram.ret (r::res.1,res.2)
    let raw := polyEval [pkt.1,v + sumE [pkt.2],pkt.2] r
    change ((sumcheck raw 3 (List.replicate rs.length none)).bind prepend).after
      (transcript M (past++[r]) next rs).1 = some (.ret (r::rs,(transcript M (past++[r]) next rs).2))
    have addtail : sumE [pkt.2] = pkt.2 := by simp [sumE]
    have value : raw = next := by
      dsimp only [raw,next,packetEval]
      rw [addtail]
      rfl
    rw [value]
    exact VerifierProgram.after_bind_of_after prepend _ _ (ih (past++[r]) next)

private theorem open_return (M : Messages) (h : Nat) (claim : KeccakClaim) (past slot : List E)
    (len : slot.length = 6) (value : E) :
    (keccakOpen h claim 0 keccakSegments value).after (transcript M past value slot).1 =
      some (.ret (slot,(foldAll slot (keccakSlotWeights h claim 0 keccakSegments)).headD [],
        (transcript M past value slot).2)) := by
  rw [keccakOpen_eq,VerifierProgram.bind_eq]
  have result := sumcheck_return M slot past value
  rw [len,← qkeccakSlotBits_eq] at result
  exact VerifierProgram.after_bind_of_after _ _ _ result

private theorem read_return (xs : List E) :
    (VerifierProgram.readScalars xs.length).after (xs.map Ev.read) = some (.ret xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((VerifierProgram.readScalars xs.length).bind (fun ys => .ret (x::ys))).after (xs.map Ev.read) = _
    exact VerifierProgram.after_bind_of_after _ _ _ ih

/-- Continue a native bind once a specified prefix has returned. Both the
consumed events and the remaining inputs are tracked by upstream 'after'. -/
private theorem continue_after {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    {xs : List Ev} {a : α} (run : p.after xs = some (.ret a)) (ys : List Ev) :
    (p.bind f).after (xs++ys) = (f a).after ys := by
  rw [VerifierProgram.after_append,VerifierProgram.after_bind_of_after f _ _ run]
  rfl

/-- Includes both native sumchecks, all 64 scalar reads, the rejection branch
and the actual returned aggregation point. The word-opening claim rides along.
The tape suffix is arbitrary and does not participate in this subprogram. -/
theorem input_result (M : Messages) (h : Nat) (c : KeccakClaim) (out : List ColumnClaim)
    (lo slot xs : List E) (hlo : lo.length = 4) (hslot : slot.length = 6) (hxs : xs.length = 64)
    (rest : List (Option E)) :
    let a := transcript M [] c.value lo
    let b := transcript M lo a.2 slot
    let weights := (foldAll slot (keccakSlotWeights h c 0 keccakSegments)).headD []
    (inputTail h c out).after (a.1 ++ (b.1 ++ xs.map Ev.read)) =
      some (if AnnexCTranscript.decodeOpening (multilinearEval c.mu lo) weights b.2 (xs.map some ++ rest) =
            some (xs,rest) then
          VerifierProgram.ret (out,lo ++ c.point.take (h-4) ++ slot,xs) else VerifierProgram.fail) := by
  dsimp only
  simp only [inputTail,VerifierProgram.bind_eq,VerifierProgram.pure_eq]
  have hA := sumcheck_return M lo [] c.value
  rw [hlo] at hA
  rw [continue_after _ _ hA,continue_after _ _ (open_return M h c lo slot hslot _)]
  have reads := read_return xs
  rw [hxs,← show kBits = 64 by rfl] at reads
  rw [VerifierProgram.after_bind_of_after _ _ _ reads]
  simp only [VerifierProgram.ret_bind]
  let w := (foldAll slot (keccakSlotWeights h c 0 keccakSegments)).headD []
  let v := (transcript M lo (transcript M [] c.value lo).2 slot).2
  let scale := multilinearEval c.mu lo
  have equiv := AnnexCTranscript.decode_opening_iff scale w v (xs.map some ++ rest) rest xs
  change some ((VerifierProgram.require (scale * dot w xs = v)).bind
      (fun _ => .ret (out,lo ++ c.point.take (h-4) ++ slot,xs))) =
    some (if AnnexCTranscript.decodeOpening scale w v (xs.map some ++ rest) = some (xs,rest)
      then .ret (out,lo ++ c.point.take (h-4) ++ slot,xs) else .fail)
  by_cases ok : scale * dot w xs = v
  · have yes := equiv.mpr ⟨hxs,rfl,ok⟩
    simp only [VerifierProgram.require,ite_eq_left ok,ite_eq_left yes,VerifierProgram.ret_bind]
  · have no := fun h => ok (equiv.mp h).2.2
    simp only [VerifierProgram.require,ite_eq_right ok,ite_eq_right no,VerifierProgram.bind]

private theorem final_append (M : Messages) (a b past : List E) (v : E) :
    (transcript M past v (a++b)).2 =
      (transcript M (past++a) (transcript M past v a).2 b).2 := by
  induction a generalizing past v with
  | nil => simp [transcript]
  | cons r rs ih =>
    simp only [List.cons_append,transcript]
    simpa only [List.append_assoc,List.singleton_append] using ih (past++[r]) (packetEval (M past v) v r)

noncomputable def uniformTapes : Nat → (List E → ℚ) → ℚ
  | 0, f => f []
  | n+1, f => (∑ r : E, uniformTapes n (fun xs => f (r::xs))) / Fintype.card E

private theorem as_tapes (M : Messages) (pay : List E → E → ℚ)
    (n : Nat) (past : List E) (v : E) :
    average M pay n past v =
      uniformTapes n (fun coins => pay (past++coins) (transcript M past v coins).2) := by
  induction n generalizing past v with
  | zero => simp [average,uniformTapes,transcript]
  | succ n ih =>
    simp only [average,uniformTapes,transcript,ih,List.append_assoc,List.singleton_append]

private theorem uniform_congr_at (n : Nat) (f g : List E → ℚ)
    (same : ∀ p : List E, p.length=n → f p=g p) : uniformTapes n f = uniformTapes n g := by
  induction n generalizing f g with
  | zero => exact same [] rfl
  | succ n ih =>
    unfold uniformTapes
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    exact ih _ _ (fun tail len => same (r::tail) (by simp [len]))

open scoped Classical in
/-- The measured event uses upstream after on the code of inputTail, its
actual point, its returned values and the actual bit-slice relation. -/
noncomputable def nativePay (M : Messages) (P : Nat) (col : Nat → K) (c : KeccakClaim)
    (out : List ColumnClaim) (slices : List E → Fin 64 → E) (p : List E) : ℚ :=
  let lo := p.take 4
  let slot := p.drop 4
  let xs := List.ofFn (slices p)
  let a := transcript M [] c.value lo
  let b := transcript M lo a.2 slot
  let pt := lo ++ c.point.take P ++ slot
  if (inputTail (P+4) c out).after (a.1 ++ (b.1 ++ xs.map Ev.read)) =
      some (.ret (out,pt,xs)) ∧ slicesTrue (P+4) col pt xs then 1 else 0

/-- The measured success event of the actual native program equals the
adaptive evaluator with the native decoder and truthful bit-slice predicate. -/
theorem native_experiment (M : Messages) (P : Nat) (col : Nat → K) (c : KeccakClaim)
    (out : List ColumnClaim) (slices : List E → Fin 64 → E) :
    uniformTapes 10 (nativePay M P col c out slices) =
      average M (NativeOpeningSumcheck.accepted P col c (fun p => List.ofFn (slices p))
        (fun p => (List.ofFn (slices p)).map some) (fun _ => [])) 10 [] c.value := by
  classical
  let xs := fun p => List.ofFn (slices p)
  let tape := fun p => (xs p).map some
  change _ = average M (NativeOpeningSumcheck.accepted P col c xs tape _) 10 [] c.value
  rw [as_tapes]
  apply uniform_congr_at
  intro p hp
  have hlo : (p.take 4).length = 4 := by simp [hp]
  have hslot : (p.drop 4).length = 6 := by simp [hp]
  have hr := input_result M (P+4) c out (p.take 4) (p.drop 4) (xs p) hlo hslot (by simp [xs]) []
  have join : (transcript M [] c.value p).2 =
      (transcript M (p.take 4) (transcript M [] c.value (p.take 4)).2 (p.drop 4)).2 := by
    simpa only [List.take_append_drop,List.nil_append] using final_append M (p.take 4) (p.drop 4) [] c.value
  simp only [List.append_nil,Nat.add_sub_cancel] at hr
  simp only [nativePay,NativeOpeningSumcheck.accepted,NativeOpeningSumcheck.scale,NativeOpeningSumcheck.row,
    List.nil_append,tape,join]
  change (if (inputTail (P+4) c out).after _ = some (.ret (out,_,xs p)) ∧ _ then _ else _) = _
  rw [hr]
  split <;> rename_i shape
  · simp only [shape,eq_self,true_and,xs]
  · simp only [shape,false_and,ite_false,reduceCtorEq,Option.some.injEq]

/-- An exact rational bound on native successful transcripts. The ten draw
coordinates are independently uniform in leanVM's actual challenge field.
The prover chooses both compressed coefficients after any earlier draws, and
all 64 terminal scalar responses may depend on all ten draws. -/
theorem native_success_bound (M : Messages) (P : Nat) (col : Nat → K) (c : KeccakClaim)
    (hc : ClaimShape P c) (out : List ColumnClaim) (slices : List E → Fin 64 → E)
    (bad : ¬ ClaimTrue (statesAt (P+4) col 12) P c) :
    uniformTapes 10 (nativePay M P col c out slices) ≤ (20 : ℚ) / 2^128 := by
  rw [native_experiment]
  exact NativeOpeningSumcheck.native_bound P col c hc M _ _ _ bad

end AnnexC.NativeOpeningTrace
