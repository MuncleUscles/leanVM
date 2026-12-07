import HonestSchedule
import NativeProverTableSurvival
import NativePackingWeight

/-! Composition of the genuine stable prover’s post-skip rows and the d3228718
wire verifier. Bus.lean:35–52 reconstructs a coefficient with the old weight
and only then samples the next challenge. Keccak.lean:115–127 invokes this
program on the pack and segment coordinates. -/
namespace AnnexC.NativeHonestSchedule

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front
open B_e3933f4c52bb99897314b41c8f98eb9fee3eb1ab3b0050ed48dedefd00960a55
open B_53e15cf089540f8185c55e2de656ab08973b0641459bd2f5874e54a10322c1c8
open HonestSchedule

set_option maxRecDepth 4096

private abbrev coeffs (w : Nat → E) (k : E) (R : HonestSchedule.Table E) (a : E) (rs : List E) :=
  Kt.sent w k R a rs (Kt.claimv w k R (a :: rs))

private def packet (w : Nat → E) (k : E) (R : HonestSchedule.Table E) (a : E) (rs : List E) : E × E :=
  ((coeffs w k R a rs).getD 1 0, (coeffs w k R a rs).getD 2 0)

private theorem next (w : Nat → E) (k : E) (R : HonestSchedule.Table E) (a : E) (rs : List E) (x : E) :
    polyEval (NativeSumcheck.message a (Kt.claimv w k R (a :: rs)) (packet w k R a rs)) x =
      Kt.claimv w k (Kt.fold R x) rs := by
  let v := coeffs w k R a rs
  let c := Kt.claimv w k R (a :: rs)
  let A := v.getD 0 0
  let B := v.getD 1 0
  let C := v.getD 2 0
  have H (t : E) : A + (B + C*t)*t = Kt.hround w k R rs t := by
    have := (honest_eval w k R a rs t).trans (Kt.claim_fold w k R rs t)
    simpa [HonestSchedule.honest,polynomialOf,coeffs,A,B,C,v] using this
  have split : c = (1+a) * A + a*(A+(B+C)) := by
    change Kt.claimv w k R (a :: rs) = _
    rw [Kt.claim_split, ← H 0, ← H 1]
    simp
  have z : c + a * (B+C) = A := by
    rw [split]
    linear_combination (a*A + a*B + a*C) * Kt.two_eq_zero' (F := E)
  rw [Kt.claim_fold,← H]
  change polyEval (NativeSumcheck.message a c (B,C)) x = _
  simp [NativeSumcheck.message,polyEval,sumE,z]
  ring

def events (w : Nat → E) (k : E) : HonestSchedule.Table E → List E → List E → List Ev
  | R, a :: rs, x :: xs =>
    let v := packet w k R a rs
    .read v.1 :: .read v.2 :: .sample x :: events w k (Kt.fold R x) rs xs
  | _, _, _ => []

def folded (R : HonestSchedule.Table E) : List E → HonestSchedule.Table E
  | [] => R
  | x :: xs => folded (Kt.fold R x) xs

/-- All fresh tapes drive the native verifier to the honest terminal summand. -/
theorem native_return (w : Nat → E) (k : E) (R : HonestSchedule.Table E) (old xs : List E)
    (len : xs.length = old.length) :
    (sumcheck (Kt.claimv w k R old) 3 (old.map some)).after (events w k R old xs) =
      some (.ret (xs, Kt.summ w k (folded R xs 0))) := by
  induction old generalizing R xs with
  | nil =>
    cases xs with
    | nil =>
      change some (VerifierProgram.ret ([], Kt.claimv w k R [])) = _
      rw [(Kt.tail_rounds w k).2 R]
      rfl
    | cons x xs => simp at len
  | cons a rs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      let v := packet w k R a rs
      let c := Kt.claimv w k R (a :: rs)
      let nc := polyEval (NativeSumcheck.message a c v) x
      let prepend := fun (q : List E × E) => VerifierProgram.ret (x :: q.1, q.2)
      change ((sumcheck nc 3 (rs.map some)).bind prepend).after (events w k (Kt.fold R x) rs xs) = _
      have h := ih (Kt.fold R x) xs (by simpa using len)
      have eq : nc = Kt.claimv w k (Kt.fold R x) rs := next _ _ _ _ _ _
      rw [eq]
      exact VerifierProgram.after_bind_of_after prepend _ _ h

/-- At the pinned stage entry, the product evaluation, packed states, wire packet
and terminal stable-prover row all use the same challenge tape. -/
theorem honest_native_pack (T : States) (P : Nat) (s : E) (w old xs : List E)
    (lengths : old.length = P+1) (tape : xs.length = old.length) :
    let weight := fun j => w.getD j 0
    let k := kappaAt s
    let R := Shat0 T P s
    (sumcheck ((Gpoly T P old w).eval s) 3 (old.map some)).after (events weight k R old xs) =
      some (.ret (xs, Kt.summ weight k (folded R xs 0))) ∧
    (Contribution.passAll (List.replicate old.length 2) (messages weight k R old) []
        ((Gpoly T P old w).eval s) xs = true ↔ HonestSchedule.tapeAgrees weight k R old xs) := by
  dsimp only
  rw [← NativeProverTableSurvival.initial T P s w old lengths]
  exact ⟨native_return _ _ _ _ _ tape, honest_tape _ _ _ old [] xs tape⟩

open Finset

/-- Position weights of an actual layer transition, with legal position and batch samples. -/
def exampleWeights : List E := keccakLinearTranspose (batchW (bitsE 0 11) 0)

private theorem sum_weights : ∑ j ∈ range 1600, exampleWeights.getD j 0 = 1 := by
  let w := batchW (bitsE 0 11) 0
  have tr := transpose_bits w (fun _ => true)
  change ∑ j ∈ range 1600, (keccakLinearTranspose w).getD j 0 = 1
  have trans : (∑ j ∈ range 1600, w.getD j 0) = ∑ j ∈ range 1600, (keccakLinearTranspose w).getD j 0 := by
    simpa [Lb,thetaB,colB,bitE] using tr
  rw [← trans]
  have at_j (j : Nat) (hj : j ∈ range 1600) : w.getD j 0 = if j = 0 then 1 else 0 := by
    have size := Finset.mem_range.mp hj
    rw [show w = batchW (bitsE 0 11) 0 from rfl,batchW_getD _ (by simp) _ size,
      eqAt_bitsE_lt (by decide : 0 < 2 ^ 11) (by omega)]
    simp
  rw [Finset.sum_congr rfl at_j]
  simp

/-- Two consecutive honest input packs have all-zero and all-one bitplanes. -/
def exampleStates : States := fun _ step _ => decide (step / 16 % 2 = 1)

private theorem plane (s : E) (z j : Nat) :
    Shat0 exampleStates 5 s z j = if z % 2 = 1 then kappaAt s else 0 := by
  have state (i : Nat) (hi : i < 16) :
      stAt exampleStates 5 z i = fun _ => decide (z % 2 = 1) := by
    funext j
    simp only [stAt,exampleStates]
    congr 1
    norm_num
    omega
  by_cases odd : z % 2 = 1
  · rw [ite_eq_left odd,Shat0,kappaAt]
    apply Finset.sum_congr rfl
    intro i hi
    simp [state i (Finset.mem_range.mp hi),odd,Lb,thetaB,colB,bitE]
  · rw [ite_eq_right odd,Shat0]
    apply Finset.sum_eq_zero
    intro i hi
    simp [state i (Finset.mem_range.mp hi),odd,Lb,thetaB,colB,bitE]

private theorem uniform_fold (s t : E) :
    Kt.fold (Shat0 exampleStates 5 s) t = fun _ _ => t * kappaAt s := by
  funext z j
  have even : 2*z % 2 = 0 := by omega
  have odd : (2*z+1) % 2 = 1 := by omega
  simp [Kt.fold,Kt.line,Kt.fa,Kt.fm,plane,even,odd]

private theorem constant_tape (w : Nat → E) (k : E) (u : Nat → E) (rs xs : List E)
    (len : xs.length = rs.length) : tapeAgrees w k (fun _ => u) rs xs := by
  have fold (y : E) : Kt.fold (fun _ => u) y = fun _ => u := by
    funext z j
    simp [Kt.fold,Kt.line,Kt.fa,Kt.fm,CharTwo.add_self_eq_zero]
  induction rs generalizing xs with
  | nil => cases xs <;> simp_all [tapeAgrees]
  | cons a rs ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      simp only [tapeAgrees,fold,or_true,true_and]
      exact ih xs (by simpa using len)

private theorem weight_eq (rs : List E) (z : Nat) : Kt.eqv rs z = eqAt rs z := by
  induction rs generalizing z with
  | nil => rw [Kt.eqv_nil,eqAt_nil]
  | cons a rs ih => rw [Kt.eqv_cons,eqAt_cons,ih]

private theorem slice (w : Nat → E) (k : E) (R : HonestSchedule.Table E) :
    Kt.claimv w k R (bitsE 0 5) = Kt.summ w k (R 0) := by
  unfold Kt.claimv
  simp only [bitsE_length,weight_eq]
  exact sum_eqAt_bitsE (by decide : 0 < 2^5) _

/-- At the deployed minimum height, the actual prover emits a valid native
packet at every fresh coordinate. On these two bitplane packs the first #159
round matches it precisely at the incoming weight. These are inputs to the
pack stage. Reachability of this state in the full VM is outside the claim. -/
theorem first_pack_coordinate (s a t : E) :
    let w := fun j => exampleWeights.getD j 0
    let k := kappaAt s
    let R := Shat0 exampleStates (keccakMinStepsLog - 4) s
    let rs := bitsE 0 5
    let c := Kt.claimv w k R (a :: rs)
    (Contribution.round 2 (fun _ => honest w k R a rs) [] c t = true ↔ t = a) ∧
      polyEval (NativeSumcheck.message a c (packet w k R a rs)) t = Kt.claimv w k (Kt.fold R t) rs := by
  dsimp only
  constructor
  · rw [round_on_table,or_iff_left_iff_imp]
    intro heq
    change Kt.claimv _ _ (Kt.fold (Shat0 exampleStates 5 s) 0) _ =
      Kt.claimv _ _ (Kt.fold (Shat0 exampleStates 5 s) 1) _ at heq
    rw [slice,slice] at heq
    simp only [uniform_fold,Kt.summ,zero_mul,one_mul,
      Kt.fm,Kt.fa,mul_zero,add_zero,Finset.sum_const_zero,CharTwo.add_self_eq_zero,
      ← Finset.sum_mul,sum_weights] at heq
    have live : kappaAt s ≠ 0 := by rw [← kappa_eq]; exact NativePackingWeight.weight_sum_ne_zero s
    exact False.elim ((mul_ne_zero live live) heq.symm)
  · exact next _ _ _ _ _ _

/-- Complete six-coordinate honest packet trace at the deployed height floor.
All native transcripts return. The credited predicate holds exactly on the
tapes whose first fresh sample equals the old weight, independently of the
other five coordinates. -/
theorem six_coordinates (s a t : E) (xs : List E) (len : xs.length = 5) :
    let w := fun j => exampleWeights.getD j 0
    let k := kappaAt s
    let R := Shat0 exampleStates 5 s
    let old := a :: bitsE 0 5
    let tape := t :: xs
    let c := (Gpoly exampleStates 5 old exampleWeights).eval s
    (sumcheck c 3 (old.map some)).after (events w k R old tape) =
      some (.ret (tape, Kt.summ w k (folded R tape 0))) ∧
      (Contribution.passAll (List.replicate 6 2) (messages w k R old) [] c tape = true ↔ t = a) := by
  dsimp only
  have h := honest_native_pack exampleStates 5 s exampleWeights (a :: bitsE 0 5) (t :: xs)
    (by simp) (by simp [len])
  refine ⟨h.1, ?_⟩
  have alt := (first_pack_coordinate s a t).1
  have known := (round_on_table (fun j => exampleWeights.getD j 0) (kappaAt s)
    (Shat0 exampleStates 5 s) a (bitsE 0 5) t).symm.trans alt
  have tail := constant_tape (fun j => exampleWeights.getD j 0) (kappaAt s)
    (fun _ => t * kappaAt s) (bitsE 0 5) xs (by simpa using len)
  have classification : tapeAgrees (fun j => exampleWeights.getD j 0) (kappaAt s)
      (Shat0 exampleStates 5 s) (a :: bitsE 0 5) (t :: xs) ↔ t = a := by
    constructor
    · exact fun both => known.mp both.1
    · intro same
      exact ⟨known.mpr same,by simpa only [uniform_fold] using tail⟩
  simpa only [List.length_cons,bitsE_length] using h.2.trans classification

noncomputable def accepting (s a : E) : Finset (Fin 6 → E) :=
  Finset.univ.filter fun t =>
    Contribution.passAll (List.replicate 6 2)
      (messages (fun j => exampleWeights.getD j 0) (kappaAt s) (Shat0 exampleStates 5 s) (a :: bitsE 0 5)) []
      ((Gpoly exampleStates 5 (a :: bitsE 0 5) exampleWeights).eval s) (List.ofFn t) = true

/-- Under six independent uniform binary-extension challenges the comparison predicate
accepts exactly 2^-128 of these honest tapes, while the actual wire stage completes on each. -/
theorem honest_fraction (s a : E) :
    (accepting s a).card = (2^128)^5 ∧
      ((accepting s a).card : ℚ) / Fintype.card (Fin 6 → E) = 1/(2:ℚ)^128 := by
  classical
  have classify (t : Fin 6 → E) : t ∈ accepting s a ↔ t 0 = a := by
    simp only [accepting,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [List.ofFn_succ]
    exact (six_coordinates s a (t 0) (List.ofFn (fun j => t j.succ)) (by simp)).2
  let f : (Fin 5 → E) → (Fin 6 → E) := fun v => Fin.cons a v
  have inj : Function.Injective f := by
    intro v u h
    funext j
    simpa [f] using congrFun h j.succ
  have image : accepting s a = Finset.univ.image f := by
    ext t
    rw [classify,Finset.mem_image]
    constructor
    · intro h
      exact ⟨Fin.tail t,Finset.mem_univ _,by simp [f,← h]⟩
    · rintro ⟨u,_,rfl⟩
      simp [f]
  have count : (accepting s a).card = (2^128)^5 := by
    rw [image,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,card_E]
  refine ⟨count,?_⟩
  rw [count,Fintype.card_fun,Fintype.card_fin,card_E]
  norm_num

end AnnexC.NativeHonestSchedule
