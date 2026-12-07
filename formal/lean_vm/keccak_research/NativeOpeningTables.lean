import SubmittedTransfer
import NativeOpeningTrace

namespace AnnexC.NativeOpeningTables
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open Finset
open AnnexC.OpeningTables

/-- On the 10-bit Boolean cube the low four index bits select an instance
and the high six select a slot. The incoming higher step point is fixed. -/
noncomputable def leftTable (P : Nat) (c : KeccakClaim) : Table E := fun z w =>
  c.mu.getD (w%16) 0 * slotW (eqKernel (c.point.drop P)) c.weights 0 2 (w/16) z

noncomputable def rightTable (P : Nat) (col : Nat → K) (c : KeccakClaim) : Table E := fun z w =>
  ∑ t ∈ range (2 ^ P), eqAt (c.point.take P) t *
    bitE ((col (w%16 + 16*t + 2^(P+4)*(w/16))).toBitVec.getLsbD z)

private theorem eq_native (p : List E) (i : Nat) : eqWeight p i = eqAt p i := by
  induction p generalizing i with
  | nil => rfl
  | cons r rs ih => simp only [OpeningTables.eqWeight,eqAt_cons,ih]

private theorem split_fold (f : Nat → E) (lo slot : List E)
    (hl : lo.length = 4) (hs : slot.length = 6) :
    fold f (lo++slot) = ∑ o ∈ range 64, eqAt slot o * ∑ i ∈ range 16, eqAt lo i * f (i+16*o) := by
  unfold OpeningTables.fold
  simp only [eq_native]
  simpa only [hs,show 2^(4+6) = 1024 by decide,show 2^6 = 64 by decide,show 2^4 = 16 by decide] using col_split (h:=4) (a:=lo) (s:=slot) hl f

theorem left_fold (P : Nat) (c : KeccakClaim) (lo slot : List E)
    (hl : lo.length=4) (hs : slot.length=6) (z : Fin 64) :
    fold (leftTable P c z) (lo++slot) = MuT c.mu lo * Ws P c z slot := by
  rw [split_fold _ lo slot hl hs]
  simp only [leftTable,MuT,Ws,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o ho
  have separate : (∑ i ∈ range 16, eqAt lo i *
        (c.mu.getD ((i+16*o)%16) 0 * slotW (eqKernel (c.point.drop P)) c.weights 0 2 ((i+16*o)/16) z)) =
      (∑ i ∈ range 16, eqAt lo i * c.mu.getD i 0) * slotW (eqKernel (c.point.drop P)) c.weights 0 2 o z := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have low := Finset.mem_range.mp hi
    have m : (i+16*o)%16=i := by omega
    have d : (i+16*o)/16=o := by omega
    rw [m,d,mul_assoc]
  rw [← Finset.mul_sum,separate]
  change _ = (∑ i ∈ range 16, eqAt lo i * c.mu.getD i 0) * _
  ring

theorem right_fold (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (lo slot : List E) (hl : lo.length=4) (hs : slot.length=6) (z : Fin 64) :
    fold (rightTable P col c z) (lo++slot) = Qs P col (lo ++ c.point.take P) z slot := by
  rw [split_fold _ lo slot hl hs]
  unfold Qs
  apply Finset.sum_congr rfl
  intro o ho
  apply congrArg (eqAt slot o * ·)
  have pack : (c.point.take P).length = P := by simp [hc.2.1]
  let g := fun x => bitE ((col (x + 2^(P+4)*o)).toBitVec.getLsbD z)
  have expand := col_split (h:=4) (a:=lo) (s:=c.point.take P) hl g
  rw [pack,Nat.add_comm 4 P] at expand
  change _ = ∑ x ∈ range (2^(P+4)), eqAt (lo++c.point.take P) x * g x
  rw [expand]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have small := Finset.mem_range.mp hi
  have m : (i+16*o)%16=i := by omega
  have d : (i+16*o)/16=o := by omega
  simp only [rightTable,m,d,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  change eqAt lo i * (eqAt (c.point.take P) t * g (i+16*t)) =
    eqAt (c.point.take P) t * (eqAt lo i * g (i+16*t))
  ring


private theorem last_value (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (p : List E) (len : p.length=10) :
    folded (leftTable P c) (rightTable P col c) p = NativeOpeningSumcheck.target P col c p := by
  let lo := p.take 4
  let slot := p.drop 4
  have hl : lo.length = 4 := by simp [lo,len]
  have hs : slot.length = 6 := by simp [slot,len]
  have ls : lo++slot=p := List.take_append_drop 4 p
  have h := fun z : Fin 64 =>
    congrArg₂ (· * ·) (left_fold P c lo slot hl hs z) (right_fold P col c hc lo slot hl hs z)
  rw [NativeOpeningSumcheck.target,ite_eq_right (by omega),Fs,cubeSum_full _ hs]
  unfold folded
  conv_lhs => rw [← ls]
  change (∑ z : Fin 64, fold (leftTable P c z) (lo++slot) * fold (rightTable P col c z) (lo++slot)) =
    MuT c.mu lo * ∑ z ∈ range 64, Ws P c z slot * Qs P col (lo++c.point.take P) z slot
  simp only [h,mul_assoc,← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun z : Nat => Ws P c z slot * Qs P col (lo++c.point.take P) z slot)]

/-- Every prefix sum reconstructed from the two fixed arrays equals the
honest claim of the actual instance or slot-opening sumcheck, including
the switch after the fourth coordinate. -/
theorem target_eq (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (p : List E) (hp : p.length ≤ 10) :
    OpeningTables.target (leftTable P c) (rightTable P col c) p = NativeOpeningSumcheck.target P col c p := by
  have go (n : Nat) (q : List E) (hn : q.length+n=10) :
      cube (folded (leftTable P c) (rightTable P col c)) n q = NativeOpeningSumcheck.target P col c q := by
    induction n generalizing q with
    | zero => exact last_value P col c hc q (by omega)
    | succ n ih =>
      rw [cube,ih (q++[0]) (by simp; omega),ih (q++[1]) (by simp; omega)]
      exact (NativeOpeningSumcheck.target_split P col c hc q (by omega)).symm
  exact go _ p (by omega)


/-- For every actual returned slice the right-hand folding table gives
exactly leanVM's bit-slice evaluation at the returned aggregation point. -/
theorem returned_slice (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (lo slot xs : List E) (hl : lo.length=4) (hs : slot.length=6)
    (valid : slicesTrue (P+4) col (lo++c.point.take P++slot) xs) (z : Fin 64) :
    xs.getD z 0 = OpeningTables.fold (rightTable P col c z) (lo++slot) := by
  rw [right_fold P col c hc lo slot hl hs z, valid.2.2 z z.isLt]
  apply slices_eq P col _ hs z
  simp [hl,hc.2.1,Nat.add_comm]

/-- At every transcript point each left-hand table entry is the precise
multiplier times the folded row coefficient in the upstream terminal guard. -/
theorem guard_weight (P : Nat) (c : KeccakClaim) (hc : ClaimShape P c)
    (lo slot : List E) (hl : lo.length=4) (hs : slot.length=6) (z : Fin 64) :
    OpeningTables.fold (leftTable P c z) (lo++slot) = multilinearEval c.mu lo *
      ((foldAll slot (keccakSlotWeights (P+4) c 0 keccakSegments)).headD []).getD z 0 := by
  rw [left_fold P c lo slot hl hs z,fold_in P c hs z.isLt]
  have mu : c.mu.length = 2^lo.length := by rw [hl,hc.1]; decide
  rw [multilinearEval_eq lo c.mu mu,MuT,hl]

/-- Native specialization of the selected portable theorem, using a fixed
q_keccak column, a well-shaped false native claim, the native challenge field,
and exactly the arrays identified with the upstream verifier above. -/
theorem native_bound (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (M : NativeOpeningTrace.Messages) (slices : List E → List E)
    (tape rest : List E → List (Option E)) (bad : ¬ ClaimTrue (statesAt (P+4) col 12) P c) :
    OpeningSumcheck.average M (success (leftTable P c) (rightTable P col c) slices tape rest)
        10 [] c.value ≤ (20:ℚ)/2^128 := by
  have wrong : c.value ≠ OpeningTables.target (leftTable P c) (rightTable P col c) [] := by
    rw [target_eq P col c hc [] (by decide)]
    simpa only [NativeOpeningSumcheck.target,List.length_nil,ite_eq_left (by decide : 0 ≤ 4),Fl_nil,ClaimTrue] using bad
  simpa only [card_E,Nat.cast_pow,Nat.cast_ofNat] using
    SubmittedTransfer.result (leftTable P c) (rightTable P col c) M slices tape rest c.value wrong


private theorem folded_dot (P : Nat) (c : KeccakClaim) (hc : ClaimShape P c)
    (lo slot xs : List E) (hl : lo.length=4) (hs : slot.length=6) (hx : xs.length=64) :
    AnnexCTranscript.dot (rows (leftTable P c) (lo++slot)) xs =
      multilinearEval c.mu lo * dot ((foldAll slot (keccakSlotWeights (P+4) c 0 keccakSegments)).headD []) xs := by
  change dot _ _ = _
  have len : (rows (leftTable P c) (lo++slot)).length = 64 := by simp [rows]
  rw [dot_eq _ xs (len.trans hx.symm),dot_eq _ xs ((fold_in_length P c hs).trans hx.symm),len,
    fold_in_length P c hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have bound := Finset.mem_range.mp hi
  let z : Fin 64 := ⟨i,bound⟩
  have weight := guard_weight P c hc lo slot hl hs z
  have inside : i < (rows (leftTable P c) (lo++slot)).length := by simpa only [len] using bound
  rw [List.getD_eq_getElem _ _ inside]
  simp only [rows,List.getElem_ofFn]
  rw [weight,mul_assoc]

/-- Transfer the scored table proof to the measured event that the pinned
program actually returns and its 64 outputs open the fixed column. -/
theorem native_return_bound (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (M : NativeOpeningTrace.Messages) (out : List ColumnClaim) (resp : List E → Fin 64 → E)
    (bad : ¬ ClaimTrue (statesAt (P+4) col 12) P c) :
    NativeOpeningTrace.uniformTapes 10 (NativeOpeningTrace.nativePay M P col c out resp) ≤
      (20:ℚ)/2^128 := by
  classical
  let xs := fun p => List.ofFn (resp p)
  let tape := fun p => (xs p).map some
  let L := leftTable P c
  let R := rightTable P col c
  rw [NativeOpeningTrace.native_experiment]
  apply le_trans _ (native_bound P col c hc M xs tape (fun _ => []) bad)
  apply OpeningSumcheck.average_mono_at _ _ _ _ _ _ 10 rfl
  intro p v len
  change NativeOpeningSumcheck.accepted P col c xs tape _ p v ≤ success L R xs tape _ p v
  unfold NativeOpeningSumcheck.accepted
  split
  · rename_i ok
    let lo := p.take 4
    let slot := p.drop 4
    have hl : lo.length=4 := by simp [lo,len]
    have hs : slot.length=6 := by simp [slot,len]
    have ls : lo++slot=p := List.take_append_drop 4 p
    have hx : (xs p).length = 64 := by simp [xs]
    have receipts : xs p = rows R p := by
      apply List.ext_getElem (by simp [xs,rows])
      intro i hi hj
      let z : Fin 64 := ⟨i,by simpa only [hx] using hi⟩
      have value := returned_slice P col c hc lo slot (xs p) hl hs ok.2 z
      rw [ls,List.getD_eq_getElem _ _ hi] at value
      simpa only [rows,List.getElem_ofFn,R] using value
    have guard := (AnnexCTranscript.decode_opening_iff ..).mp ok.1
    have dotVal : 1 * AnnexCTranscript.dot (rows L p) (xs p) = v := by
      rw [one_mul,← ls,folded_dot P c hc lo slot (xs (lo++slot)) hl hs (by simp [xs]),ls]
      exact guard.2.2
    have dec := (AnnexCTranscript.decode_opening_iff 1 (rows L p) v (tape p) [] (xs p)).mpr
      ⟨hx,by simp [tape],dotVal⟩
    unfold success
    rw [ite_eq_left ⟨dec,receipts⟩]
  · unfold success
    split <;> norm_num

end AnnexC.NativeOpeningTables
