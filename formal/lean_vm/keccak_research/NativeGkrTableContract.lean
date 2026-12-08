import NativeGkrPowMirror

namespace AnnexC.GkrTransfer.Pow.Table
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.TablePoint
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Returning a deterministic function of the last result changes neither the
native cost budget nor the preimage of its postcondition. -/
theorem remove_final_map {A B : Type} (p : VerifierProgram A) (f : A → B) (height n : Nat)
    (Q : B → Prop) (h : VerifierProgram.Costs height (p.bind fun a => .ret (f a)) n Q) :
    VerifierProgram.Costs height p n (fun a => Q (f a)) := by
  induction p generalizing n with
  | ret a => exact h
  | fail => trivial
  | read k ih | sample k ih => exact ⟨h.1,fun c => ih c _ (h.2 c)⟩
  | grind b k ih => exact ⟨h.1,ih _ h.2⟩
  | commit ht w k ih => exact ⟨h.1,h.2.1,ih _ h.2.2⟩
  | query i ps k ih => exact ⟨h.1,fun rows => ih rows _ (h.2 rows)⟩

attribute [local irreducible] tablePhase tablePhaseClaims keccakPhase GrindFloor

/-- The upstream cost certificate for the claim-collecting program yields
the same budget on the real table phase which returns points and values. -/
theorem table_cost {l : Layout} (hl : LayoutBounds l) (bus : BusResult) (hb : ClaimsShort bus.claims)
    (height : Nat) :
    VerifierProgram.Costs height (tablePhase l bus) tableCost
      (fun rows => ClaimsShort (bus.claims ++ tableColumnClaims rows)) := by
  have h := costs_tablePhase (height:=height) hl bus hb
  rw [Claims.tablePhaseClaims_eq] at h
  exact remove_final_map (tablePhase l bus) _ _ _ ClaimsShort h

private theorem before {A B : Type} {p : VerifierProgram A} {k : A → VerifierProgram B}
    (hk : ∀ a, GrindFloor (k a) 36) : GrindFloor (p >>= k) 36 := by
  simpa only [Nat.zero_add] using floor_add (floor_zero p) hk

/-- Every returning path of the deployed table, public-input and Keccak phases
together still includes the twelve native three-bit product grinds. -/
theorem stages_floor (l : Layout) (bus : BusResult) (input : Digest256) :
    GrindFloor (stages keccakPhase l bus input) 36 := by
  unfold stages
  apply before (p:=tablePhase l bus)
  intro evs
  apply before (p:=publicInputPhase l input)
  intro _
  have inner : GrindFloor (keccakPhase l evs) 36 := by
    unfold keccakPhase
    exact keccak_floor _ _ _
  simpa only [VerifierProgram.pure_eq,Nat.add_zero] using floor_add inner (fun r => floor_zero (.ret (instanceClaim evs,r)))

end AnnexC.GkrTransfer.Pow.Table
