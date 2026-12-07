import CreditedSlices
import NativeOpeningTables

/-! The stable prover's gathered-and-folded input replies at leanVM d3228718.
See crates/stable_prover/keccak_gkr/src/open.rs:58–89,130–156. -/
namespace AnnexC.ProducerSlices

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr
open Finset
namespace Rust
export B_ed852f45707ffa2000897ddb22cd2f6c287f2c9387af071afb2526075715bd2b.Ko
  (slice pword peq slices_spec)
end Rust

/-- Each slot contains 16 low instances per pack. The final 64-pack chunk
may be partial. The stable prover transposes words and uses its byte LUT. -/
noncomputable def gathered (P : Nat) (col : Nat → K) (pack : List E)
    (slot instanceIdx : Nat) (z : Fin 64) : E :=
  Rust.slice (eqAt pack) (2^P) (fun n => (col n).toBitVec) (2^(P+4))
    ((2^P+63)/64) slot instanceIdx z

private theorem gather_sum (P : Nat) (col : Nat → K) (pack : List E)
    (o i : Nat) (hi : i < 16) (z : Fin 64) :
    gathered P col pack o i z =
      ∑ y ∈ range (2^P), eqAt pack y * bitE ((col (i+16*y+2^(P+4)*o)).toBitVec.getLsbD z) := by
  unfold gathered
  rw [Rust.slices_spec.2.2 _ _ _ _ _ _ _ _ z.isLt]
  let n := 2^P
  have chunks : n ≤ 64*((n+63)/64) := by omega
  rw [← Nat.add_sub_of_le chunks, Finset.sum_range_add]
  have zero_tail : (∑ y ∈ range (64*((n+63)/64)-n),
      (if (Rust.pword (fun a => (col a).toBitVec) (2^(P+4)) o i (n+y)).getLsbD z
        then Rust.peq (eqAt pack) (2^P) (n+y) else 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    simp [Rust.peq,n]
  change (∑ y ∈ range n, _) + _ = _
  rw [zero_tail,add_zero]
  apply Finset.sum_congr rfl
  intro y hy
  have small := mem_range.mp hy
  have size : 2^(P+4) = 16*n := by simp [n,pow_add,Nat.mul_comm]
  have inside : 16*y+i < 2^(P+4) := by rw [size]; omega
  have addr : o*2^(P+4)+16*y+i = i+16*y+2^(P+4)*o := by
    rw [Nat.mul_comm o]; omega
  simp only [Rust.pword,inside,ite_true,Rust.peq,show y<2^P from small,addr]
  cases (col (i+16*y+2^(P+4)*o)).toBitVec.getLsbD z <;> simp [bitE]

/-- At the final opening the producer folds first over the 16 low instances
and then over the 64 slots. -/
noncomputable def response (P : Nat) (col : Nat → K) (c : KeccakClaim)
    (lo slot : List E) (z : Fin 64) : E :=
  ∑ o ∈ range 64, eqAt slot o * ∑ i ∈ range 16, eqAt lo i * gathered P col (c.point.take P) o i z

theorem response_eq (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (lo slot : List E) (hl : lo.length = 4) (z : Fin 64) :
    response P col c lo slot z = Qs P col (lo ++ c.point.take P) z slot := by
  unfold response Qs
  apply Finset.sum_congr rfl
  intro o _
  apply congrArg (eqAt slot o * ·)
  let f := fun x => bitE ((col (x + 2^(P+4)*o)).toBitVec.getLsbD z)
  have expand := col_split (h:=4) (a:=lo) (s:=c.point.take P) hl f
  have pack : (c.point.take P).length = P := by simp [hc.2.1]
  rw [pack,Nat.add_comm 4 P] at expand
  change _ = ∑ x ∈ range (2^(P+4)), eqAt (lo++c.point.take P) x * f x
  rw [expand]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [gather_sum P col _ o i (mem_range.mp hi) z,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  change eqAt lo i * (eqAt (c.point.take P) y * f (i+16*y)) =
    eqAt (c.point.take P) y * (eqAt lo i * f (i+16*y))
  ring

theorem responses_true (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (lo slot : List E) (hl : lo.length=4) (hs : slot.length=6) :
    slicesTrue (P+4) col (lo++c.point.take P++slot) (List.ofFn (response P col c lo slot)) := by
  have ha : (lo++c.point.take P).length=P+4 := by simp [hl,hc.2.1,Nat.add_comm]
  refine ⟨by rw [List.length_append,ha,hs],by simp,?_⟩
  intro i hi
  have reach : i < (List.ofFn (response P col c lo slot)).length := by simpa using hi
  rw [List.getD_eq_getElem _ _ reach,slices_eq P col ha hs i,List.getElem_ofFn]
  exact response_eq P col c hc lo slot hl ⟨i,hi⟩

/-- Even when the prover supplies arbitrary terminal words, checking them
against the stable gather is equivalent to the native bit-opening predicate. -/
theorem responses_iff (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (lo slot xs : List E) (hl : lo.length=4) (hs : slot.length=6) :
    slicesTrue (P+4) col (lo++c.point.take P++slot) xs ↔
      xs = List.ofFn (response P col c lo slot) := by
  have computed := responses_true P col c hc lo slot hl hs
  constructor
  · intro h
    apply List.ext_getElem (h.2.1.trans computed.2.1.symm)
    intro i hi hj
    have iz : i < 64 := by simpa only [h.2.1] using hi
    have same := (h.2.2 i iz).trans (computed.2.2 i iz).symm
    simpa only [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] using same
  · rintro rfl
    exact computed

open NativeOpeningTrace

/-- Acceptance of the native opening on a real producer response. Both
sumchecks are interactive and the prover may adapt the coefficients. -/
noncomputable def returnPay (M : Messages) (P : Nat) (col : Nat → K)
    (c : KeccakClaim) (out : List ColumnClaim) (p : List E) : ℚ := by
  classical
  let lo := p.take 4
  let slot := p.drop 4
  let xs := List.ofFn (response P col c lo slot)
  let a := transcript M [] c.value lo
  let b := transcript M lo a.2 slot
  exact if (inputTail (P+4) c out).after (a.1 ++ (b.1 ++ xs.map Ev.read)) =
      some (.ret (out,lo ++ c.point.take P ++ slot,xs)) then 1 else 0

private theorem tapes_congr (n : Nat) (f g : List E → ℚ)
    (eq : ∀ p : List E, p.length = n → f p = g p) : uniformTapes n f = uniformTapes n g := by
  induction n generalizing f g with
  | zero => exact eq [] rfl
  | succ n ih =>
    unfold uniformTapes
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact ih _ _ (fun tail len => eq (x::tail) (by simp [len]))

/-- On a false incoming claim, native acceptance with the stable prover's
terminal words has mass at most 20/2^128. Truthfulness of these 64 replies
is derived from the word column and the transposed byte-LUT computation. -/
theorem native_return_bound (P : Nat) (col : Nat → K) (c : KeccakClaim)
    (hc : ClaimShape P c) (M : Messages) (out : List ColumnClaim)
    (wrong : ¬ ClaimTrue (statesAt (P+4) col 12) P c) :
    uniformTapes 10 (returnPay M P col c out) ≤ (20 : ℚ)/2^128 := by
  let vals := fun p : List E => response P col c (p.take 4) (p.drop 4)
  refine le_trans (le_of_eq (tapes_congr 10 _ (nativePay M P col c out vals) ?_))
    (NativeOpeningTables.native_return_bound P col c hc M out vals wrong)
  intro p hp
  have valid := responses_true P col c hc (p.take 4) (p.drop 4) (by simp [hp]) (by simp [hp])
  simp only [returnPay,nativePay,vals]
  split <;> rename_i taken
  · rw [ite_eq_left ⟨taken, valid⟩]
  · rw [ite_eq_right (fun h => taken h.1)]

end AnnexC.ProducerSlices
