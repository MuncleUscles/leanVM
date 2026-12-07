module

public import SignedRounds
import LeanVM.ToMathlib.Finset

/-! Signed KoalaBear⁵ wire arithmetic used by the remaining Annex C checks.
Natural-number masks, permutations and indices are public layout constants. -/

@[expose] public section
namespace AnnexC.SignedArithmetic

open AnnexC.PackedEvaluation
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.Compile

noncomputable abbrev words (xs : List E) := xs.map encode
noncomputable def zero : Wires := encode 0
noncomputable def one : Wires := encode 1

theorem get_map {α β : Type} (f : α → β) (xs : List α) (i : Nat) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

theorem head_map {α β : Type} (f : α → β) (xs : List α) (d : α) :
    (xs.map f).headD (f d) = f (xs.headD d) := by cases xs <;> rfl

theorem range_map {α : Type} (n : Nat) (f : Nat → α) (xs : List α) (d : α)
    (len : xs.length = n) (atIndex : ∀ i < n, f i = xs.getD i d) :
    (List.range n).map f = xs := by
  apply List.ext_getElem (by simp [len])
  intro i hi hx
  have lt : i < n := by simpa using hi
  simpa only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hx, Option.getD_some] using atIndex i lt

noncomputable def sum (xs : List Wires) : Wires := xs.foldl addWords zero

private theorem sumFrom (xs : List E) (x : E) :
    (words xs).foldl addWords (encode x) = encode (xs.foldl (· + ·) x) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => simpa only [words,List.map_cons,List.foldl_cons,add_correct] using ih (x+y)

theorem sum_eq (xs : List E) : sum (words xs) = encode (sumE xs) := sumFrom xs 0

private theorem zip_map {α β γ δ : Type} (f : α → β) (g : α → α → γ) (k : β → β → δ)
    (j : γ → δ) (hk : ∀ a b, k (f a) (f b) = j (g a b)) (xs ys : List α) :
    List.zipWith k (xs.map f) (ys.map f) = (List.zipWith g xs ys).map j := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys <;> simp [hk,ih]

noncomputable def dotW (xs ys : List Wires) := sum (List.zipWith mulWords xs ys)

theorem dot_eq (xs ys : List E) : dotW (words xs) (words ys) = encode (dot xs ys) := by
  unfold dotW
  rw [zip_map encode (· * ·) mulWords encode mul_correct, sum_eq]
  rfl

noncomputable def eqWeights (xs : List Wires) := xs.foldl (fun w r =>
  w.map (fun x => mulWords x (addWords one r)) ++ w.map (fun x => mulWords x r)) [one]

theorem eqWeights_eq (xs : List E) : eqWeights (words xs) = words (eqKernel xs) := by
  let step := fun (w : List E) (r : E) => w.map (· * (1+r)) ++ w.map (· *r)
  let gate := fun (w : List Wires) (r : Wires) =>
    w.map (fun x => mulWords x (addWords one r)) ++ w.map (fun x => mulWords x r)
  have aux (vs : List E) (w : List E) :
      (words vs).foldl gate (words w) = words (vs.foldl step w) := by
    induction vs generalizing w with
    | nil => rfl
    | cons v vs ih =>
      have e : gate (words w) (encode v) = words (step w v) := by
        simp only [gate, step, words, one, add_correct, List.map_append, List.map_map,
          Function.comp_def, mul_correct]
      exact (congrArg (fun ws => (words vs).foldl gate ws) e).trans (ih _)
  exact aux xs [1]

noncomputable def powersW (acc s : Wires) : Nat → List Wires
  | 0 => []
  | n+1 => acc :: powersW (mulWords acc s) s n

theorem powers_eq (n : Nat) (a s : E) :
    powersW (encode a) (encode s) n = words (powersFrom a s n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [powersW,powersFrom,words,List.map_cons,mul_correct,ih]

noncomputable def selected {α : Type} (xs : List α) (keep : α → Bool) (v : α → Wires) :=
  sum ((xs.filter keep).map v)

theorem selected_eq {α : Type} (xs : List α) (keep : α → Bool) (v : α → E) :
    selected xs keep (fun a => encode (v a)) =
      encode (sumE (xs.filterMap fun a => if keep a then some (v a) else none)) := by
  have sel : xs.filterMap (fun a => if keep a then some (v a) else none) = (xs.filter keep).map v := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases h : keep x <;> simp [h,ih]
  rw [sel, selected, ← sum_eq]
  simp [words,List.map_map,Function.comp_def]

noncomputable def instanceWeights (s : Wires) : List Wires :=
  let ps := powersW one s embedBits
  rmfeEmbed.map fun mask => selected (List.range embedBits) mask.testBit (fun i => ps.getD i zero)

theorem instance_eq (s : E) : instanceWeights (encode s) = words (keccakInstanceWeights s) := by
  simp only [instanceWeights,one,powers_eq,zero,words,get_map,selected_eq,
    keccakInstanceWeights,powers,List.map_map,Function.comp_def]

private theorem mask_zip (ms : List E) (masks : List Nat) (bit : Nat) :
    selected ((words ms).zip masks) (fun p => p.2.testBit bit) Prod.fst =
    encode (sumE ((ms.zip masks).filterMap fun (m, mask) =>
      if mask.testBit bit then some m else none)) := by
  have aux : ((((words ms).zip masks).filter (fun p => p.2.testBit bit)).map Prod.fst =
      words ((ms.zip masks).filterMap fun (m,mask) => if mask.testBit bit then some m else none)) := by
    induction ms generalizing masks with
    | nil => rfl
    | cons m ms ih =>
      cases masks with
      | nil => rfl
      | cons mask masks =>
        cases h : mask.testBit bit <;> simp [words,h] at ih ⊢ <;> exact ih _
  exact (congrArg sum aux).trans (sum_eq _)

noncomputable def project (mu product : List Wires) : Wires :=
  sum ((List.range productBits).map fun i =>
    mulWords (selected (mu.zip rmfeProject) (fun p => p.2.testBit i) Prod.fst) (product.getD i zero))

theorem project_eq (c : KeccakClaim) (product : List E) :
    project (words c.mu) (words product) = encode (projectedOf c product) := by
  unfold project projectedOf
  rw [← sum_eq]
  simp only [mask_zip,zero,words,get_map,mul_correct,List.map_map,Function.comp_def]

noncomputable def iota (P step : Nat) (pt w : List Wires) : Wires :=
  let weights := eqWeights (pt.drop P)
  sum ((List.range keccakSegments).map fun seg =>
    let rc := keccakRC.getD (keccakDepth*(seg+1)-step-1) 0
    mulWords (weights.getD seg zero)
      (selected (List.range 64) rc.toNat.testBit (fun j => w.getD j zero)))

theorem iota_eq (P step : Nat) (c : KeccakClaim) :
    iota P step (words c.point) (words c.weights) = encode (iotaOf P step c) := by
  unfold iota iotaOf
  rw [← sum_eq]
  simp only [words, ← List.map_drop,eqWeights_eq,zero,get_map,selected_eq,
    mul_correct,List.map_map,Function.comp_def]

noncomputable def batchWeights (localPoint : List Wires) (b : Wires) : List Wires :=
  let e := eqWeights localPoint
  (List.range keccakBits).map fun j => addWords (e.getD j zero)
    (mulWords b (addWords (e.getD (keccakAlong j 4) zero) (mulWords b (e.getD (keccakAlong j 3) zero))))

theorem batch_eq (p : List E) (b : E) :
    batchWeights (words p) (encode b) = words (batchW p b) := by
  simp only [batchWeights,batchW,eqWeights_eq,zero,words,get_map,mul_correct,add_correct,
    List.map_map,Function.comp_def]

noncomputable def transposeWeights (w : List Wires) : List Wires :=
  let g := fun j => w.getD (rhoPiDst j) zero
  let col := fun x z => sum ((List.range 5).map fun y => g (64*(x+5*y)+z))
  (List.range keccakBits).map fun p =>
    addWords (addWords (g p) (col ((p/64%5+1)%5) (p%64))) (col ((p/64%5+4)%5) ((p%64+1)%64))

theorem transpose_eq (w : List E) :
    transposeWeights (words w) = words (keccakLinearTranspose w) := by
  apply range_map _ _ _ zero (by simp [words,keccakLinearTranspose_length,keccakBits])
  intro i hi
  rw [show zero = encode 0 by rfl, get_map, keccakLinearTranspose_getD w hi]
  have col (x z : Nat) :
      sum ((List.range 5).map fun y => encode (w.getD (rhoPiDst (64*(x+5*y)+z)) 0)) =
        encode (colL (gOf w) x z) := by
    rw [colL, Finset.sum_range_eq_sum_map_range, ← sumE_eq_sum, ← sum_eq]
    simp only [words,List.map_map,Function.comp_def,gOf]
  simp only [thetaT,words,get_map,col,add_correct,gOf]

noncomputable def foldW (r : Wires) : List Wires → List Wires
  | a::b::xs => addWords (mulWords a (addWords one r)) (mulWords b r) :: foldW r xs
  | _ => []

private theorem fold_eq (r : E) : ∀ xs : List E,
    foldW (encode r) (words xs) = words (foldPairs r xs)
  | [] => rfl
  | [_] => rfl
  | a::b::xs => by simp only [words,List.map_cons,foldW,foldPairs,one,add_correct,mul_correct,fold_eq r xs]

noncomputable def mle (xs pt : List Wires) := (pt.foldl (fun v r => foldW r v) xs).headD zero

theorem mle_eq (xs pt : List E) : mle (words xs) (words pt) = encode (multilinearEval xs pt) := by
  have aux (vs w : List E) : (words vs).foldl (fun v r => foldW r v) (words w) =
      words (vs.foldl (fun v r => foldPairs r v) w) := by
    induction vs generalizing w with
    | nil => rfl
    | cons x vs ih =>
      simp only [words,List.map_cons,List.foldl_cons,fold_eq,ih]
  rw [mle,aux,multilinearEval]
  exact head_map encode _ 0

noncomputable def slotRows (h : Nat) (point w : List Wires) (first count : Nat) : List (List Wires) :=
  let seg := eqWeights (point.drop (h-4))
  (List.range 64).map fun o => (List.range 64).map fun z =>
    if 25*first ≤ o ∧ o < 25*(first+count) ∧ z < 64 then
      mulWords (seg.getD (o/25-first) zero) (w.getD (64*(o%25)+z) zero)
    else zero

theorem slots_eq (h : Nat) (c : KeccakClaim) (f n : Nat) (hfn : f+n ≤ 2) :
    slotRows h (words c.point) (words c.weights) f n = (keccakSlotWeights h c f n).map words := by
  unfold slotRows
  apply range_map 64 _ ((keccakSlotWeights h c f n).map words) [] (by simp [slotWeights_length _ _ _ _ hfn])
  intro o ho
  rw [show ([] : List Wires) = words ([] : List E) by rfl, get_map]
  apply range_map 64 _ _ zero (by
    rw [words,List.length_map]; exact slotWeights_row_length h c f n hfn ho)
  intro z _
  simp only [zero,words,← List.map_drop,eqWeights_eq,get_map,mul_correct,
    slotWeights_getD h c f n hfn ho,slotW]
  split <;> rfl

noncomputable def foldRows (point : List Wires) (table : List (List Wires)) :=
  point.foldl (fun rows r => (List.range (rows.length/2)).map fun i =>
    List.zipWith (fun lo hi => addWords lo (mulWords r (addWords lo hi)))
      (rows.getD (2*i) []) (rows.getD (2*i+1) [])) table

theorem foldRows_eq (p : List E) (table : List (List E)) :
    foldRows (words p) (table.map words) = (foldAll p table).map words := by
  induction p generalizing table with
  | nil => rfl
  | cons r rs ih =>
    let pairs := fun (rows : List (List E)) => (List.range (rows.length/2)).map fun i =>
      List.zipWith (fun lo hi => lo+r*(lo+hi)) (rows.getD (2*i) []) (rows.getD (2*i+1) [])
    have cell (a b : List E) : List.zipWith (fun lo hi => addWords lo (mulWords (encode r) (addWords lo hi)))
        (words a) (words b) = words (List.zipWith (fun lo hi => lo+r*(lo+hi)) a b) :=
      zip_map encode _ _ encode (fun x y => by simp only [add_correct,mul_correct]) a b
    have get (i : Nat) : (table.map words).getD i [] = words (table.getD i []) :=
      get_map words table i []
    simpa only [foldRows,foldAll,words,List.map_cons,List.foldl_cons,List.length_map,get,
      cell,pairs,List.map_map,Function.comp_def] using ih (pairs table)

noncomputable def checkEq (a b : Wires) : VerifierProgram Unit := by
  classical exact VerifierProgram.require (∀ i, a i - b i = 0)

theorem check_eq (a b : E) : checkEq (encode a) (encode b) = VerifierProgram.require (a=b) := by
  classical
  have pair : (∀ i, encode a i - encode b i = 0) ↔ a=b := by
    simp only [sub_eq_zero,← funext_iff,encode_injective.eq_iff]
  simp only [checkEq,VerifierProgram.require,pair]

end AnnexC.SignedArithmetic
