module

public import SignedVerifier
public import LeanVM.Protocol.Keccak.Complete

/-! An explicit honest native column and a valid signed-wire run for every
message whose padded permutation path fits in the batch. -/

@[expose] public section
namespace AnnexC.HonestTable

open AnnexC.Native AnnexC.SignedArithmetic
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Whir.Complete

def column (h : Nat) (input : Nat → KeccakState) (n : Nat) : K :=
  let slot := n / 2^h
  let x := n % 2^h
  if slot < 25 then laneWord (input x) slot
  else if slot < 50 then laneWord (roundsFrom 0 12 (input x)) (slot-25) else 0

private theorem lookup (h : Nat) (input : Nat → KeccakState) {x : Nat} (hx : x < 2^h)
    (s : Nat) : column h input (x + 2^h*s) =
      (if s < 25 then laneWord (input x) s
       else if s < 50 then laneWord (roundsFrom 0 12 (input x)) (s-25) else 0) := by
  simp only [column,Nat.add_mul_div_left _ _ (by positivity : 0 < 2^h),
    Nat.div_eq_of_lt hx,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

private theorem from_lanes (h seg x : Nat) (col : Nat → K) (state : KeccakState)
    (cells : ∀ i < 25, col (x + 2^h*(25*seg+i)) = laneWord state i) :
    inState h col seg x = state := by
  apply Vector.ext
  intro i hi
  have hl := lane_inState h col seg x hi
  rw [cells i hi] at hl
  exact ((lane_eq _ hi).symm.trans hl).trans (lane_eq state hi)

private theorem input_at (h : Nat) (input : Nat → KeccakState) {x : Nat} (hx : x < 2^h) :
    inState h (column h input) 0 x = input x := by
  apply from_lanes
  intro i hi
  simp only [Nat.mul_zero,Nat.zero_add,lookup h input hx,ite_eq_left hi]

private theorem mid_at (h : Nat) (input : Nat → KeccakState) {x : Nat} (hx : x < 2^h) :
    inState h (column h input) 1 x = roundsFrom 0 12 (input x) := by
  apply from_lanes
  intro i hi
  simp only [Nat.mul_one,lookup h input hx,ite_eq_right (show ¬25+i<25 by omega),
    ite_eq_left (show 25+i<50 by omega),Nat.add_sub_cancel_left]

private theorem joined (a : KeccakState) :
    roundsFrom 12 12 (roundsFrom 0 12 a) = keccakF1600 a := by
  unfold roundsFrom keccakF1600
  rw [← List.foldl_append]
  rfl

private theorem good (h : Nat) (input : Nat → KeccakState) (pt : List E) :
    agrees h (column h input) (fun x => keccakF1600 (input x)) pt := by
  constructor
  · intro l hl
    rw [reported,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hl]
    apply Finset.sum_congr rfl
    intro x hx
    dsimp only
    rw [mid_at h input (Finset.mem_range.mp hx),joined]
  · intro l hl
    apply Finset.sum_congr rfl
    intro x hx
    have hlt := Finset.mem_range.mp hx
    dsimp only
    rw [input_at h input hlt,lookup h input hlt]
    simp only [ite_eq_right (show ¬25+l<25 by omega),ite_eq_left (show 25+l<50 by omega),
      Nat.add_sub_cancel_left]

/-- Every message with a fitting number of padded blocks has an honest table
and path. For every instance point of the right dimension the upstream honest
script passes every signed verifier check, including both final openings. -/
theorem padded_witness (P : Nat) (msg : List UInt8)
    (fits : msg.length / rate + 1 ≤ 2^(P+4)) :
    ∃ (col : Nat → K) (out : Nat → KeccakState) (path : List (Fin (2^(P+4)))),
      Trace.replay msg (path.map (row (P+4) col out)) = some (keccak256 msg) ∧
      RegionValid (P+4) col ∧ ∀ pt : List E, pt.length = P+4 → ∀ cs : Commits,
        Follows (fun cs' a r => cs'=cs ∧ a=r ∧ (∀ c ∈ r.1, colTrue (P+4) col c) ∧
          slicesTrue (P+4) col r.2.1 r.2.2 ∧ r.1.length=1)
          (hKeccak P col pt (reported (P+4) out pt))
          (SignedVerifier.checkedVerifier P pt (words (reported (P+4) out pt))) cs := by
  obtain ⟨rs,valid,replay⟩ := Trace.replay_complete msg
  have hr : rs.length ≤ 2^(P+4) := (Trace.replay_sound replay).1 ▸ fits
  let input := fun x => (rs.getD x default).1
  let out := fun x => keccakF1600 (input x)
  let col := column (P+4) input
  let path := List.ofFn fun i : Fin rs.length => (⟨i.val,lt_of_lt_of_le i.isLt hr⟩ : Fin (2^(P+4)))
  refine ⟨col,out,path,?_,?_,?_⟩
  · have eq : path.map (row (P+4) col out) = rs := by
      apply List.ext_getElem (by simp [path])
      intro i _ hi
      have hrow := valid rs[i] (List.getElem_mem hi)
      simp only [path,List.getElem_map,List.getElem_ofFn,row,col,input_at _ _ (hi.trans_le hr),out,
        input,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
      exact Prod.ext rfl hrow.symm
    rwa [eq]
  · intro x hx
    rw [mid_at _ _ hx,input_at _ _ hx]
  · intro pt hp cs
    have both := good (P+4) input pt
    have ok (xs : List E) : ∀ w ∈ words xs, PackedEvaluation.canonical w := by
      intro w hw
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
      exact SignedVerifier.encoding_ok x
    simp only [SignedVerifier.checkedVerifier,ite_eq_left (ok _),SignedVerifier.verifier_eq]
    exact follows_keccak P col hp (by simp [reported]) both.1 both.2 cs

end AnnexC.HonestTable
