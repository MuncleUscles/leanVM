import ConsumedRows
import LeanVM.Protocol.EndToEnd.Front.KeccakBridge

namespace AnnexC.StackMiddle
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front

/-- At each row, use the actual region input and the 25 output columns read from the same
native candidate. The output cells are derived from the last twelve rounds on its middle. -/
def cells (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (x : Fin (2 ^ s.τ 5)) : Trace.Row :=
  ((keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
    (toI prog s q)) 0 x,
   Vector.ofFn fun l : Fin 25 =>
    (((leanIsaInstance prog s).column (toI prog s q) (outCol l)).values.getD x 0).lane)

private theorem decode (a : KeccakState) (l : Fin 25) : (laneWord a l).lane = a[l.val] :=
  lane_eq a l.isLt

private theorem cells_eq (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (x : Fin (2 ^ s.τ 5)) : cells prog s q x = ConsumedRows.row (s.τ 5) (qkOf (verifierLayout prog s) q) x := by
  apply Prod.ext
  · exact state_eq_inState prog s q 0 (by decide) x
  · apply Vector.ext
    intro i hi
    change (Vector.ofFn _)[i] = _
    rw [Vector.getElem_ofFn]
    let a := roundsFrom 12 12 (inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)
    let l : Fin 25 := ⟨i,hi⟩
    have read : (((leanIsaInstance prog s).column (toI prog s q) (outCol l)).values.getD x 0).lane =
        (laneWord a l).lane := congrArg K.lane (outCol_getD prog s q l x.isLt)
    exact read.trans (decode a l)

/-- A bad digest from the pinned sponge on any complete path through the native stack
is detected on at least (2^128−1)^h challenge tuples by one consumed middle lane. -/
theorem detection (prog : LeanIsaProgram) (s : Sizes) (q : Column (verifierLayout prog s).stackLog)
    (path : List (Fin (2 ^ s.τ 5))) (msg : List UInt8) (digest : Digest256)
    (ok : Trace.replay msg (path.map (cells prog s q)) = some digest) (wrong : digest ≠ keccak256 msg) :
    ∃ (i : Fin (2 ^ s.τ 5)) (l : Fin 25), i ∈ path ∧
      NativeMiddle.middleTable (s.τ 5) (qkOf (verifierLayout prog s) q) l i ≠ 0 ∧
      (2^128-1 : Nat)^(s.τ 5) ≤ NativeMiddle.detected (Finset.univ : Finset E).toList
        (NativeMiddle.middleTable (s.τ 5) (qkOf (verifierLayout prog s) q) l) (s.τ 5) [] := by
  have eq : cells prog s q = ConsumedRows.row (s.τ 5) (qkOf (verifierLayout prog s) q) :=
    funext (cells_eq prog s q)
  rw [eq] at ok
  exact ConsumedRows.any_wrong_replay _ _ _ _ _ ok wrong

end AnnexC.StackMiddle
