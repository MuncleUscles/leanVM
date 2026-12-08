import NativeOodConcrete
import LeanVM.Protocol.EndToEnd.Complete.BusLayout

namespace AnnexC.BusFloor
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete

/-- At least seventeen push blocks in the KECCAK table, counted directly
from the table definitions in the pinned verifier. -/
theorem push_count : 17 ≤ (refSide 5 .push).length := by decide

/-- KECCAK alone fills more than 8192 leaves, including when it has zero
active rows. The committed table has at least 512 padded rows per block. -/
theorem bus_depth (prog : LeanIsaProgram) (s : Sizes) : 14 ≤ busDepth prog s := by
  let weight (t : Fin 6) := (refSide t .push).length * 2 ^ s.τ t
  have hits : 17 * 512 ≤ weight 5 := Nat.mul_le_mul push_count
    (Nat.pow_le_pow_right (by decide : 0 < 2) s.minSteps_le)
  have total := total_le_depth prog s
  rw [blockTotal_sideSizes,pushBlocks,sum_flatten_ofFn] at total
  simp only [List.map_map,Function.comp_def,List.map_const',List.sum_replicate,smul_eq_mul] at total
  have src : weight 5 ≤ ∑ t : Fin 6, weight t :=
    Finset.single_le_sum (f:=weight) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have lim : 17 * 512 ≤ 2 ^ busDepth prog s :=
    (hits.trans src).trans ((Nat.le_add_left _ _).trans total)
  by_contra! h
  have top := Nat.pow_le_pow_right (by decide : 0 < 2) (show busDepth prog s ≤ 13 by omega)
  omega

/-- The nonce in the deployed bus prefix is checked at no less than eleven
bits on every real layout. This counts bits requested by the program; it says
nothing about independence of the response from the preceding opening. -/
theorem bus_grind (prog : LeanIsaProgram) (s : Sizes) :
    let l := verifierLayout prog s
    11 ≤ busGrindingBits (busLayout [0,l.logMemory,l.logBytecode] l.push).depth := by
  dsimp only
  rw [busLayout_depth_verifier,busGrindingBits,grindingBits]
  have low : 2^14 ≤ 2^busDepth prog s := Nat.pow_le_pow_right (by decide) (bus_depth prog s)
  have no : ¬2^busDepth prog s ≤ 1 := by omega
  rw [ite_eq_right no]
  have l : 13 ≤ Nat.log2 (2^busDepth prog s-1) := (Nat.le_log2 (by omega)).2 (by omega)
  change 11 ≤ Nat.log2 (2^busDepth prog s-1)+1-3
  omega

end AnnexC.BusFloor
