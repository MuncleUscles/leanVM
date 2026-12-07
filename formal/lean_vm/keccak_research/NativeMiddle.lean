import ProposedLane
import DerivedRoundCompat

namespace AnnexC.NativeMiddle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakGkr
open B_40a6882ca36d74527677f309b2d217b48d658d50bcc7a0076bcfb2e21ff53290.Keccak256Pad
open B_63b995bac3fdf6b5d5277fe397324cba5814f283c1537d34f9bca78f54166145.AnnexC.PaddedRows

private abbrev Words := Fin 25 → UInt64
private def words (s : KeccakState) : Words := fun i => s[i.val]
private theorem from_words (s : KeccakState) : Vector.ofFn (words s) = s := by
  ext i hi
  simp [words]
private theorem list_words (s : KeccakState) : List.ofFn (words s) = s.toList := by
  rw [← Vector.toList_ofFn,from_words]
private def segment (m : Nat) (s : Words) := words (roundsFrom (12*m) 12 (Vector.ofFn s))
private theorem compose (s : Words) : List.ofFn (segment 1 (segment 0 s)) = keccakF (List.ofFn s) := by
  simp only [segment,from_words,list_words]
  rw [←Vector.toList_ofFn,DerivedRoundCompat.permutation]
  apply congrArg Vector.toList
  unfold roundsFrom keccakF1600
  rw [←List.foldl_append]
  rfl

/-- The factorization and candidate are the upstream implementations; the lane
word embeds through the native 64-bit base field and native extension field. -/
noncomputable def middleTable (h : Nat) (col : Nat → K) (l : Fin 25) (i : Nat) : E :=
  ofK (laneWord (roundsFrom 0 12 (inState h col 0 i)) l) - ofK (col (i+2^h*(25+l)))

theorem native_count (h : Nat) (col : Nat → K) (domain : List E) (nod : domain.Nodup)
    (msg : List UInt8) (trace : List (List UInt8 × Fin (2^h))) (final : List UInt64)
    (ordered : trace.map Prod.fst = blocks msg ++ [padBlock (tail msg) 1])
    (read_ok : readRows (fun i : Fin (2^h) => (inState h col 0 i).toList)
      (fun i => (roundsFrom 12 12 (inState h col 1 i)).toList) trace (List.replicate 25 0) = some final)
    (wrong : squeeze final ≠ specHash keccakF 1 msg) :
    ∃ (br : List UInt8 × Fin (2^h)) (l : Fin 25), br ∈ trace ∧ middleTable h col l br.2 ≠ 0 ∧
      (domain.length-1)^h ≤ nonzero domain h (middleTable h col l) := by
  let input := fun i => words (inState h col 0 i)
  let middle := fun i => words (inState h col 1 i)
  let encode := fun w : UInt64 => ofK (K.ofLane w)
  have inj (a b : UInt64) (eq : encode a = encode b) : a=b :=
    congrArg K.lane (ofK_injective eq)
  have read' : readRows (fun i : Fin (2^h) => List.ofFn (input i))
      (fun i => List.ofFn (segment 1 (middle i))) trace (List.replicate 25 0) = some final := by
    simpa only [input,middle,segment,from_words,list_words] using read_ok
  obtain ⟨br,l,mem,ne,bound⟩ := touched_distance h input middle _ _ _ compose encode inj
    domain nod msg trace final ordered read' wrong
  have delta (i : Nat) : encode (segment 0 (input i) l) - encode (middle i l) = middleTable h col l i := by
    simp only [input,middle,segment,from_words,words,encode,middleTable,laneWord]
    simp only [←lane_eq _ l.isLt,lane_inState h col 1 i l.isLt]
    rfl
  refine ⟨br,l,mem,?_,?_⟩
  · rw [←delta,sub_ne_zero]
    exact fun eq => ne (inj _ _ eq)
  · simpa only [delta] using bound

/-- Count the actual native multilinear tests on ordered challenge words.
The accumulator is in upstream transcript order, with the low bit first. -/
noncomputable def detected (domain : List E) (δ : Nat → E) : Nat → List E → Nat
  | 0, acc => if foldT δ acc 0 = 0 then 0 else 1
  | k+1, acc => (domain.map fun r => detected domain δ k (acc++[r])).sum

theorem count_fold (domain : List E) (δ : Nat → E) (k : Nat) (acc : List E) :
    nonzero domain k (foldT δ acc) = detected domain δ k acc := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    change (domain.map _).sum = (domain.map _).sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    have step : restrict (foldT δ acc) r = foldT δ (acc ++ [r]) := by
      funext j
      rw [foldT_snoc]
      unfold restrict
      linear_combination -(CharTwo.two_eq_zero (R := E)) * (r * foldT δ acc (2*j))
    rw [step,ih]

theorem count_empty (domain : List E) (δ : Nat → E) (h : Nat) :
    nonzero domain h δ = detected domain δ h [] := by
  have empty : foldT δ [] = δ := funext (foldT_nil δ)
  simpa only [empty] using count_fold domain δ h []

/-- A nonzero counted value fails the actual native middle-state test. -/
theorem detected_fails (h : Nat) (col : Nat → K) (l : Fin 25) (pt : List E)
    (len : pt.length = h) (hit : foldT (middleTable h col l) pt 0 ≠ 0) : ¬ midAgree h col pt := by
  intro agree
  have eq := agree l l.isLt
  have atZero : ZeroOn (middleTable h col l) pt h := by
    apply (zeroOn_full _ len).mpr
    simpa only [middleTable,mul_sub,Finset.sum_sub_distrib,stepMle] using sub_eq_zero.mpr eq
  apply hit
  apply atZero
  rw [len,Nat.sub_self]
  decide

/-- Count on the full native field, with arbitrary message length and repeated row identities. -/
theorem all_challenges (h : Nat) (col : Nat → K)
    (msg : List UInt8) (trace : List (List UInt8 × Fin (2^h))) (final : List UInt64)
    (ordered : trace.map Prod.fst = blocks msg ++ [padBlock (tail msg) 1])
    (read_ok : readRows (fun i : Fin (2^h) => (inState h col 0 i).toList)
      (fun i => (roundsFrom 12 12 (inState h col 1 i)).toList) trace (List.replicate 25 0) = some final)
    (wrong : squeeze final ≠ specHash keccakF 1 msg) :
    ∃ (br : List UInt8 × Fin (2^h)) (l : Fin 25), br ∈ trace ∧ middleTable h col l br.2 ≠ 0 ∧
      (2^128-1 : Nat)^h ≤ detected (Finset.univ : Finset E).toList (middleTable h col l) h [] := by
  classical
  obtain ⟨br,l,mem,ne,bound⟩ := native_count h col _ Finset.univ.nodup_toList msg trace final ordered read_ok wrong
  refine ⟨br,l,mem,ne,?_⟩
  simpa only [Finset.length_toList,Finset.card_univ,card_E,count_empty] using bound

end AnnexC.NativeMiddle
