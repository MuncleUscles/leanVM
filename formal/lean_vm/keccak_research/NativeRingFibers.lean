import RingFibers
import LeanVM.Protocol.EndToEnd.Front.RingFidelity

namespace AnnexC.NativeRingFibers
open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Ring LeanVM.Protocol.LeanIsa
open LeanVM.Semantics LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open Finset Classical

/-- The expanded target agrees with the verifier's two Horner evaluations. -/
theorem eval_target (s : Fin 64 → E) (f g : Fin 8 → E) :
    RingFibers.target ringW s f g = Ring.ringTarget (List.ofFn s) (List.ofFn f) (List.ofFn g) :=
  (ringTarget_eq s f g).symm

theorem tapes (s z : Fin 64 → E) :
    (univ.filter (fun v : Fin 16 → E => RingBad (List.ofFn s) z (List.ofFn v))).card =
      RingFibers.hits ringW s z := by
  unfold RingFibers.hits
  refine Finset.card_equiv (Fin.appendEquiv 8 8).symm fun v => ?_
  obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv 8 8).surjective v
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  show RingBad (List.ofFn s) z (List.ofFn (Fin.append a b : Fin 16 → E)) ↔ _
  rw [RingBad,take_ofFn_append,drop_ofFn_append,fOf_append,gOf_append,Equiv.symm_apply_apply,← eval_target]
  rfl

theorem native_count (s z : Fin 64 → E) (wrong : s ≠ z) :
    let n := (univ.filter (fun v : Fin 16 → E => RingBad (List.ofFn s) z (List.ofFn v))).card
    let q : Nat := 2^128
    n = q^15 + RingFibers.nullCount ringW (s-z) * (q^8-q^7) ∧ n+q^14 ≤ 2*q^15 := by
  dsimp only
  rw [tapes,←card_E]
  exact RingFibers.certificate _ _ _ (exists_frobPair_ne (sub_ne_zero.mpr wrong))

/-- Exactly the accepting final stack claims, with the layout and the slice extension
of the given stack fixed before the verifier samples its sixteen ring challenges. -/
theorem actual_stack (prog : LeanIsaProgram) (sizes : Sizes) (stack : Column (verifierLayout prog sizes).stackLog)
    (pt : List E) (hp : pt.length = sizes.τ 5 + 6) (sv : Fin 64 → E)
    (wrong : sv ≠ fun i : Fin 64 => sliceExt (sizes.τ 5) (qkAt ((blocks prog sizes).offset (keccakBlock prog sizes)) stack) pt i) :
    let n := (univ.filter (fun v : Fin 16 → E =>
      let r := Front.ringResult pt sv (List.ofFn v)
      StackClaim.Holds _ (ringSwitchClaim (verifierLayout prog sizes) r.1 r.2) stack)).card
    let z := fun i : Fin 64 => sliceExt (sizes.τ 5) (qkAt ((blocks prog sizes).offset (keccakBlock prog sizes)) stack) pt i
    let q : Nat := 2^128
    n = q^15 + RingFibers.nullCount ringW (sv-z) * (q^8-q^7) ∧ n+q^14 ≤ 2*q^15 := by
  dsimp only
  have hl := ringLayoutHyp_verifierLayout prog sizes
  let z : Fin 64 → E := fun i => sliceExt (sizes.τ 5) (qkAt ((blocks prog sizes).offset (keccakBlock prog sizes)) stack) pt i
  have events : (univ.filter (fun v : Fin 16 → E =>
        let r := Front.ringResult pt sv (List.ofFn v)
        StackClaim.Holds _ (ringSwitchClaim (verifierLayout prog sizes) r.1 r.2) stack)) =
      univ.filter (fun v : Fin 16 → E => RingBad (List.ofFn sv) z (List.ofFn v)) := by
    apply Finset.filter_congr; intro v _
    have ht : (List.ofFn v).length = 16 := List.length_ofFn
    rw [ringBad_iff ht]
    simp only [Front.ringResult, take_eq_ofFn_fOf ht, drop_eq_ofFn_gOf ht]
    exact ringClaim_holds_iff hl.placement hl.aligned hl.fits stack hp _ _ _
  rw [events]
  exact native_count sv z wrong

end AnnexC.NativeRingFibers
