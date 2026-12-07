import OpeningSumcheck

/-! The ten-bit opening cubature uses four low instance coordinates followed
by six slot coordinates. The left 64-lane table contains the instance
multiplier times the slot weights; the right table contains the committed
bit-slice evaluations at the incoming higher instance coordinates. Both
tables are fixed before the ten independent challenges.
leanVM@d3228718, formal/lean_vm/LeanVM/Protocol/Keccak/Gkr.lean:513-590,735-752. -/
namespace AnnexC.OpeningTables

open Finset Polynomial
open AnnexC.OpeningSumcheck
variable {F : Type} [Field F]

/-- Equality weight, least-significant bit first, as in the pinned
Keccak/Multilinear.lean:40-43. The binary field has 1-r = 1+r. -/
def eqWeight : List F → Nat → F
  | [], _ => 1
  | r::rs, i => (if i%2=1 then r else 1+r) * eqWeight rs (i/2)

def fold (entries : Nat → F) (p : List F) : F :=
  ∑ i ∈ range 1024, eqWeight p i * entries i

abbrev Table (F : Type) := Fin 64 → Nat → F

def rows (table : Table F) (p : List F) : List F := List.ofFn (fun z => fold (table z) p)

def folded (L R : Table F) (p : List F) : F :=
  ∑ z : Fin 64, fold (L z) p * fold (R z) p

/-- Summation over the remaining binary cube. The iteration order puts the
next challenge before every suffix, as in native cubeSum. -/
def cube (f : List F → F) : Nat → List F → F
  | 0, p => f p
  | n+1, p => cube f n (p++[0]) + cube f n (p++[1])

def target (L R : Table F) (p : List F) : F := cube (folded L R) (10-p.length) p

private theorem eq_affine (pre post : List F) (i : Nat) :
    ∃ a b : F, ∀ r, eqWeight (pre++r::post) i = a+b*r := by
  induction pre generalizing i with
  | nil =>
    by_cases h : i%2=1
    · exact ⟨0,eqWeight post (i/2),by intro r; simp [eqWeight,h,mul_comm]⟩
    · refine ⟨eqWeight post (i/2),eqWeight post (i/2),?_⟩
      intro r
      simp only [List.nil_append,eqWeight,ite_eq_right h]
      ring
  | cons x pre ih =>
    obtain ⟨a,b,ab⟩ := ih (i/2)
    let w := if i%2=1 then x else 1+x
    refine ⟨w*a,w*b,?_⟩
    intro r
    simp only [List.cons_append,eqWeight,ab,w]
    ring

private theorem fold_affine (f : Nat → F) (pre post : List F) :
    ∃ a b : F, ∀ r, fold f (pre++r::post) = a+b*r := by
  classical
  choose a b ab using eq_affine pre post
  refine ⟨∑ i ∈ range 1024, a i*f i,∑ i ∈ range 1024, b i*f i,?_⟩
  intro r
  simp only [fold,ab,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem folded_quadratic (L R : Table F) (pre post : List F) :
    ∃ a b c : F, ∀ r, folded L R (pre++r::post) = a+(b+c*r)*r := by
  classical
  choose a b ab using fun z => fold_affine (L z) pre post
  choose e f ef using fun z => fold_affine (R z) pre post
  refine ⟨∑ z, a z*e z, ∑ z, (a z*f z+b z*e z), ∑ z, b z*f z,?_⟩
  intro r
  simp only [folded,ab,ef,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem cube_quadratic (L R : Table F) (pre : List F) (n : Nat) (post : List F) :
    ∃ a b c : F, ∀ r, cube (folded L R) n (pre++r::post) = a+(b+c*r)*r := by
  induction n generalizing post with
  | zero => exact folded_quadratic L R pre post
  | succ n ih =>
    obtain ⟨a,b,c,h⟩ := ih (post++[0])
    obtain ⟨d,e,f,k⟩ := ih (post++[1])
    refine ⟨a+d,b+e,c+f,?_⟩
    intro r
    simp only [cube,List.append_assoc,List.cons_append,h,k]
    ring

private theorem honest (L R : Table F) (p : List F) (hp : p.length < 10) :
    ∃ H : F[X], H.natDegree ≤ 2 ∧ H.eval 0 + H.eval 1 = target L R p ∧
      ∀ r, H.eval r = target L R (p++[r]) := by
  let n := 10-(p.length+1)
  have size : 10 - p.length = n + 1 := by dsimp [n]; omega
  obtain ⟨a,b,c,abc⟩ := cube_quadratic L R p n []
  let H : F[X] := C a + (C b + C c * X) * X
  have values (r : F) : H.eval r = target L R (p++[r]) := by
    simpa only [H,eval_add,eval_C,eval_mul,eval_X,target,List.length_append,List.length_singleton,n]
      using (abc r).symm
  refine ⟨H,?_,?_,values⟩
  · dsimp [H]; compute_degree
  · rw [values,values]
    simp only [target,size,cube,List.length_append,List.length_singleton,n]

private theorem product_rows {n : Nat} (f g : Fin n → F) :
    List.zipWith (· * ·) (List.ofFn f) (List.ofFn g) = List.ofFn (fun i => f i*g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.ofFn_succ,List.zipWith_cons_cons]
    rw [ih]

private theorem weighted_rows (L R : Table F) (p : List F) :
    AnnexCTranscript.dot (rows L p) (rows R p) = folded L R p := by
  classical
  simp only [AnnexCTranscript.dot,rows,folded,product_rows,← List.sum_eq_foldl,List.sum_ofFn]

variable [Fintype F] [DecidableEq F]

/-- A successful terminal opening must satisfy the verifier guard on the
received messages; each of its 64 scalar values must equal the corresponding
multilinear evaluation of the same precommitted table. -/
noncomputable def success (L R : Table F) (slices : List F → List F)
    (tape rest : List F → List (Option F)) (p : List F) (c : F) : ℚ :=
  if AnnexCTranscript.decodeOpening 1 (rows L p) c (tape p) = some (slices p,rest p) ∧
     slices p = rows R p then 1 else 0

/-- No polynomial-family assumption: the two fixed arrays define the honest
value at every prefix and every returned slice. The quantifiers permit the
two scalar messages to depend on every earlier challenge and all terminal
messages to depend on the complete point. -/
theorem opening_soundness [CharP F 2] (L R : Table F) (message : List F → F → F × F)
    (slices : List F → List F) (tape rest : List F → List (Option F))
    (initial : F) (bad : initial ≠ target L R []) :
    average message (success L R slices tape rest) 10 [] initial ≤ 20/(Fintype.card F : ℚ) := by
  classical
  let H := fun p : List F => if h : p.length < 10 then (honest L R p h).choose else 0
  have fam (p : List F) (h : p.length < 10) :
      (H p).natDegree ≤ 2 ∧ (H p).eval 0 + (H p).eval 1 = target L R p ∧
      ∀ r, (H p).eval r = target L R (p++[r]) := by
    simpa only [H,dite_eq_left h] using (honest L R p h).choose_spec
  apply le_trans _ (input_opening_bound message (target L R) (fun _ => 1) (rows L) slices tape rest H initial bad fam)
  apply average_mono_at _ _ _ _ _ _ 10 rfl
  intro p c hp
  unfold success
  split
  · rename_i h
    have weighted : (1:F)*AnnexCTranscript.dot (rows L p) (slices p) = target L R p := by
      rw [h.2,one_mul,weighted_rows]
      simp only [target,hp,Nat.sub_self,cube]
    unfold payoff
    rw [ite_eq_left ⟨h.1,weighted⟩]
  · unfold payoff
    split <;> norm_num

end AnnexC.OpeningTables
