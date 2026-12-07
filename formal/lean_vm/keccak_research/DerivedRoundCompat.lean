import Std.Tactic.BVDecide
import CreditedPadding
import LeanVM.Protocol.Keccak.Candidate

namespace AnnexC.DerivedRoundCompat
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakGkr
open B_40a6882ca36d74527677f309b2d217b48d658d50bcc7a0076bcfb2e21ff53290.Keccak256Pad

private theorem read {n : Nat} (a : Vector UInt64 n) (i : Nat) :
    lane a.toList i = a.toArray.getD i 0 := by
  simp only [lane,List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?]
  change a.toArray.toList[i]?.getD 0 = a.toArray[i]?.getD 0
  rw [Array.getElem?_toList]

private theorem gen {α : Type} (n : Nat) (f : Nat → α) :
    (List.range n).map f = (Vector.ofFn (fun i : Fin n => f i)).toList := by
  rw [Vector.toList_ofFn]
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp

private theorem rot (a : UInt64) (n : Nat) : rotl a n = Keccak.rot a n := by
  by_cases h : n = 0
  · subst n
    simp [rotl,Keccak.rot]
    bv_decide
  · simp [rotl,Keccak.rot,h]

private theorem mutate (f : Nat → UInt64) (ls : List Nat) (v : KeccakState) :
    ls.foldl (fun b i => b.set (keccakPi i) (f i)) v.toList =
      (ls.foldl (fun b i => b.setIfInBounds (keccakPi i) (f i)) v).toList := by
  apply List.foldl_hom
  intro _ _
  exact Vector.toList_setIfInBounds.symm

private theorem get_map (f : Nat → UInt64) {i n : Nat} (hi : i < n) :
    lane ((List.range n).map f) i = f i := by
  simp [lane,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]

private def par (s : List UInt64) := (List.range 5).map fun i =>
  lane s i ^^^ lane s (i+5) ^^^ lane s (i+10) ^^^ lane s (i+15) ^^^ lane s (i+20)
private def diff (c : List UInt64) := (List.range 5).map fun x =>
  lane c ((x+4)%5) ^^^ rotl (lane c ((x+1)%5)) 1
private def thetaList (v d : List UInt64) := (List.range 25).map fun i => lane v i ^^^ lane d (i%5)
private def rhoPi (a : List UInt64) := (List.range 25).foldl
  (fun b i => b.set (PI i) (rotl (lane a i) (RHO.getD i 0))) (List.replicate 25 0)
private def nonlinear (b : List UInt64) := (List.range 25).map fun i =>
  lane b i ^^^ (~~~lane b (5*(i/5)+(i%5+1)%5) &&& lane b (5*(i/5)+(i%5+2)%5))
private def addRC (s : List UInt64) (rc : UInt64) := s.set 0 (lane s 0 ^^^ rc)

set_option maxHeartbeats 2400000 in
/-- Equality of an arbitrary round at every 25-lane input; verifies both layouts and the word operations. -/
theorem round_eq (v : KeccakState) (rc : UInt64) : round v.toList rc = (Keccak.round v rc).toList := by
  let c : Vector UInt64 5 := Vector.ofFn fun x => Keccak.lane v x ^^^ Keccak.lane v (x+5) ^^^
    Keccak.lane v (x+10) ^^^ Keccak.lane v (x+15) ^^^ Keccak.lane v (x+20)
  let d := fun x => c.toArray.getD ((x+4)%5) 0 ^^^ Keccak.rot (c.toArray.getD ((x+1)%5) 0) 1
  let a : KeccakState := Vector.ofFn fun i => Keccak.lane v i ^^^ d (i%5)
  let b : KeccakState := (List.range 25).foldl (fun b i => b.setIfInBounds (keccakPi i)
    (Keccak.rot (Keccak.lane a i) (keccakRho.getD i 0))) (Vector.replicate 25 0)
  have theta (i : Nat) : Keccak.lane v i ^^^ d (i%5) =
      Keccak.lane v i ^^^ c.toArray.getD ((i+4)%5) 0 ^^^ Keccak.rot (c.toArray.getD ((i+1)%5) 0) 1 := by
    have e : (i%5+4)%5 = (i+4)%5 := by omega
    have t : (i%5+1)%5 = (i+1)%5 := by omega
    simp only [d,e,t,UInt64.xor_assoc]
  have chi (i : Nat) :
      5*(i/5)+(i%5+1)%5 = i-i%5+(i+1)%5 ∧ 5*(i/5)+(i%5+2)%5 = i-i%5+(i+2)%5 := by omega
  have C : (List.range 5).map (fun i => lane v.toList i ^^^ lane v.toList (i+5) ^^^
      lane v.toList (i+10) ^^^ lane v.toList (i+15) ^^^ lane v.toList (i+20)) = c.toList := by
    simp only [read]
    exact gen _ _
  have D (j : Nat) (hj : j<5) : lane ((List.range 5).map (fun x =>
      lane c.toList ((x+4)%5) ^^^ rotl (lane c.toList ((x+1)%5)) 1)) j = d j := by
    rw [get_map _ hj]
    simp only [read,rot,d]
  have A : (List.range 25).map (fun i => lane v.toList i ^^^ lane ((List.range 5).map (fun x =>
      lane c.toList ((x+4)%5) ^^^ rotl (lane c.toList ((x+1)%5)) 1)) (i%5)) = a.toList := by
    calc
      _ = (List.range 25).map (fun i => Keccak.lane v i ^^^ d (i%5)) := by
        apply List.map_congr_left
        intro i _
        rw [D _ (Nat.mod_lt _ (by decide)),read]
        rfl
      _ = _ := gen _ _
  have aa : a = Vector.ofFn (fun i : Fin 25 => Keccak.lane v i ^^^ c.toArray.getD ((i.val+4)%5) 0 ^^^
      Keccak.rot (c.toArray.getD ((i.val+1)%5) 0) 1) := by
    apply Vector.ext
    intro i hi
    simp only [a,Vector.getElem_ofFn,theta]
  have B : (List.range 25).foldl (fun b i => b.set (PI i) (rotl (lane a.toList i) (RHO.getD i 0)))
      (List.replicate 25 0) = b.toList := by
    rw [← Vector.toList_replicate]
    simp only [rot,read]
    exact mutate _ _ _
  let g := fun i => Keccak.lane b i ^^^ (~~~ Keccak.lane b (i-i%5+(i+1)%5) &&& Keccak.lane b (i-i%5+(i+2)%5))
  have G : (List.range 25).map (fun i => lane b.toList i ^^^
      (~~~lane b.toList (5*(i/5)+(i%5+1)%5) &&& lane b.toList (5*(i/5)+(i%5+2)%5))) =
      (Vector.ofFn (fun i : Fin 25 => g i)).toList := by
    simp only [read, (chi _).1, (chi _).2]
    exact gen _ _
  let z : KeccakState := Vector.ofFn fun i : Fin 25 => g i
  have l0 : par v.toList = c.toList := C
  have l1 : thetaList v.toList (diff c.toList) = a.toList := A
  have l2 : rhoPi a.toList = b.toList := B
  have l3 : nonlinear b.toList = z.toList := G
  have l4 : addRC z.toList rc = (z.setIfInBounds 0 (Keccak.lane z 0 ^^^ rc)).toList := by
    unfold addRC
    rw [read,Vector.toList_setIfInBounds]
    rfl
  change addRC (nonlinear (rhoPi (thetaList v.toList (diff (par v.toList))))) rc = _
  rw [l0,l1,l2,l3,l4]
  apply congrArg Vector.toList
  have native (aa' : KeccakState) (eq : aa' = Vector.ofFn (fun i : Fin 25 => Keccak.lane v i ^^^
      c.toArray.getD ((i.val+4)%5) 0 ^^^ Keccak.rot (c.toArray.getD ((i.val+1)%5) 0) 1)) :
      (let bb := (List.range 25).foldl (fun u i => u.setIfInBounds (keccakPi i)
          (Keccak.rot (Keccak.lane aa' i) (keccakRho.getD i 0))) (Vector.replicate 25 0)
       let zz : KeccakState := Vector.ofFn (fun i : Fin 25 => Keccak.lane bb i ^^^
          (~~~Keccak.lane bb (i.val-i.val%5+(i.val+1)%5) &&& Keccak.lane bb (i.val-i.val%5+(i.val+2)%5)))
       zz.setIfInBounds 0 (Keccak.lane zz 0 ^^^ rc)) = Keccak.round v rc := by
    subst aa'
    rfl
  exact native a aa

/-- The order and all 24 64-bit values agree with the upstream verifier. -/
theorem schedule_eq : RC = keccakRC := rfl

theorem fold_eq (constants : List UInt64) (v : KeccakState) :
    constants.foldl round v.toList = (constants.foldl Keccak.round v).toList := by
  induction constants generalizing v with
  | nil => rfl
  | cons rc rest ih => simpa only [List.foldl_cons,round_eq] using ih (Keccak.round v rc)

theorem segments (v : KeccakState) :
    (RC.take 12).foldl round v.toList = (roundsFrom 0 12 v).toList ∧
    (RC.drop 12).foldl round v.toList = (roundsFrom 12 12 v).toList := by
  constructor
  · exact fold_eq _ v
  · exact fold_eq _ v

theorem permutation (v : KeccakState) : keccakF v.toList = (keccakF1600 v).toList := fold_eq _ v

end AnnexC.DerivedRoundCompat
