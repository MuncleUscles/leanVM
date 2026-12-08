import NativeGkrConcrete

namespace AnnexC.GkrTransfer
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def fingerprintStart (vs : VerifierProgramState) (u : KeccakState) (answer nonce : E) (rest : List E) :=
  {vs with sponge := clean u,stream:=answer::nonce::rest}

/-- Retain the actual final sponge at beta, including the guard on the nonce. -/
private theorem beta_trace (width : Nat) (pos : width ≠ 0) (vs : VerifierProgramState)
    (u : KeccakState) (answer nonce : E) (rest : List E) :
    Compile.run perm (BusBeta.weightsPrefix width) (fingerprintStart vs u answer nonce rest) =
    (do
      let v ← perm (busInput u answer nonce)
      if powOk width (Keccak.lane v 2) then
        trail perm 16 v fun zs w => pure (some (challengeOf v::zs,{vs with sponge:=clean w,stream:=rest}))
      else pure none) := by
  have cut := bus_run perm width pos vs u answer nonce rest
    (fun _ c => (VerifierProgram.sampleChallenges 16).bind fun cs => .ret (c::cs))
  rw [show Compile.run perm (BusBeta.weightsPrefix width) (fingerprintStart vs u answer nonce rest) = _ from cut]
  apply congrArg (fun f => perm (busInput u answer nonce) >>= f)
  funext v
  split
  · exact samples_run perm 16 {vs with stream:=rest} v (fun cs => .ret (challengeOf v::cs))
  · rfl

private def finished (vs : VerifierProgramState) (rest : List E)
    (o : Option (List E × VerifierProgramState)) :=
  o.map fun p => (p.1,{vs with sponge:=clean p.2.sponge.state,stream:=rest})

private theorem beta_finished (width : Nat) (pos : width ≠ 0) (vs : VerifierProgramState)
    (u : KeccakState) (answer nonce : E) (rest : List E) :
    let act := Compile.run perm (BusBeta.weightsPrefix width) (fingerprintStart vs u answer nonce rest)
    finished vs rest <$> act = act := by
  dsimp only
  rw [beta_trace width pos vs u answer nonce rest,map_bind]
  apply congrArg (fun f => perm (busInput u answer nonce) >>= f)
  funext v
  split
  · simp only [trail_map,map_pure,finished,Option.map_some,clean]
  · simp only [map_pure,finished,Option.map_none]

private theorem beta_risk (width : Nat) (pos : width ≠ 0) (vs : VerifierProgramState)
    (u : KeccakState) (answer nonce : E) (rest : List E) (log : Edges) {H : Nat}
    (room : H < population KeccakState) (fresh : Common.forwardLookup log (busInput u answer nonce) = none)
    (size : log.length+17 ≤ H) :
    mean ((Compile.run perm (BusBeta.weightsPrefix width) (fingerprintStart vs u answer nonce rest)).run log)
      (fun p => p.1.elim 0 (fun r => risk H p.2 r.2.sponge.state)) ≤ 17 * repeatCharge H := by
  let x := busInput u answer nonce
  let ok := fun v => powOk width (Keccak.lane v 2)
  let erase := fun o : Option (List E × VerifierProgramState) => o.map (fun p => p.2.sponge.state)
  let act := Compile.run perm (BusBeta.weightsPrefix width) (fingerprintStart vs u answer nonce rest)
  have cut : erase <$> act = (perm x >>= fun v => if ok v then some <$> lastTail 16 v else pure none) := by
    dsimp only [act]
    rw [beta_trace width pos vs u answer nonce rest,map_bind]
    apply congrArg (fun f => perm x >>= f)
    funext v
    by_cases h : ok v = true
    · simp only [show powOk width (Keccak.lane v 2) = true from h,h,ite_true,trail_map,lastTail,map_pure,
        erase,Option.map_some,clean]
    · simp only [ite_eq_right h,ite_eq_right (show ¬ powOk width (Keccak.lane v 2) = true from h),map_pure]
      rfl
  let f := fun p : Option KeccakState × Edges => p.1.elim 0 (fun v => risk H p.2 v)
  have eq : mean ((erase <$> act).run log) f = mean (act.run log)
      (fun p => p.1.elim 0 (fun r => risk H p.2 r.2.sponge.state)) := by
    rw [StateT.run_map,mean_map']
    apply congrArg
    funext p
    cases p.1 <;> rfl
  change mean (act.run log) _ ≤ _
  rw [←eq,cut]
  apply (guard_bound (perm x) (lastTail 16) ok log (fun p => risk H p.2 p.1)).trans
  rw [←last_expand]
  exact last_risk 16 log x fresh size room

private theorem shift {A : Type} (P : ProbComp A) (f g : A → ℝ≥0∞) (c : ℝ≥0∞) :
    mean P (fun z => f z+c+g z) = mean P f+c+mean P g := by
  unfold mean
  simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]

/-- The fingerprint's grind, all sixteen weights, beta, and the complete GKR walk share
one permutation and one log. The comparator retains the real fingerprint distribution. -/
theorem bus_through_gkr (prog : LeanIsaProgram) (sizes : Sizes) (ha : sizes.Admissible prog)
    (vs : VerifierProgramState) (u : KeccakState) (answer nonce : E) (rest : List E) (log : Edges)
    (fresh : Common.forwardLookup log (busInput u answer nonce) = none) (size : log.length+17 ≤ 2^128)
    (pay : List E → E × List E × List E → List E → ℝ≥0∞) (unit : ∀ ws g xs, pay ws g xs ≤ 1) :
    let l := verifierLayout prog sizes
    let w := bits l
    let depth := (busLayout [0,l.logMemory,l.logBytecode] l.push).depth
    let P := (Compile.run perm (BusBeta.weightsPrefix w) (fingerprintStart vs u answer nonce rest)).run log
    mean P (fun p => p.1.elim 0 fun r => real (pay r.1) (verifyGkrGrandProducts depth) r.2 p.2) ≤
      mean P (fun p => p.1.elim 0 fun r => ideal (pay r.1) (verifyGkrGrandProducts depth) r.2.stream) +
        (2:ℝ≥0∞)⁻¹ ^ 436 + 17 * repeatCharge (2^128) := by
  dsimp only
  let l := verifierLayout prog sizes
  let w := bits l
  let d := (busLayout [0,l.logMemory,l.logBytecode] l.push).depth
  let G := verifyGkrGrandProducts d
  let act := Compile.run perm (BusBeta.weightsPrefix w) (fingerprintStart vs u answer nonce rest)
  let P := act.run log
  let T := Option (List E × VerifierProgramState) × Edges
  let live := fun (p:T) => p.1.elim 0 fun r => real (pay r.1) G r.2 p.2
  let ref := fun (p:T) => p.1.elim 0 fun r => ideal (pay r.1) G r.2.stream
  let fee := fun (p:T) => p.1.elim 0 fun r => risk (2^128) p.2 r.2.sponge.state
  let eps := (2:ℝ≥0∞)⁻¹ ^ 436
  have pos : w ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) (bus_grind prog sizes))
  have room : 2^128 < population KeccakState := by rw [state_count]; decide
  have projected (f : T → ℝ≥0∞) : mean P f = mean P (fun p => f (finished vs rest p.1,p.2)) := by
    have eq := beta_finished w pos vs u answer nonce rest
    change finished vs rest <$> act = act at eq
    calc
      _ = mean ((finished vs rest <$> act).run log) f := by rw [eq]
      _ = _ := by rw [StateT.run_map,mean_map']
  have pt (p:T) : live (finished vs rest p.1,p.2) ≤
      ref (finished vs rest p.1,p.2)+eps+fee (finished vs rest p.1,p.2) := by
    obtain ⟨_|⟨ws,s⟩,edges⟩ := p
    · simp [finished,live,ref,fee]
    · let state := {vs with sponge:=clean s.sponge.state,stream:=rest}
      change real (pay ws) G state edges ≤ ideal (pay ws) G rest + eps + risk (2^128) edges s.sponge.state
      by_cases bad : sharedCap edges s.sponge.state ∨ 2^128 < edges.length
      · rw [risk,Rom.ind_of bad]
        exact (mean_cap _ _ 1 (paid_cap (pay ws) (unit ws))).trans le_add_self
      · rw [risk,Rom.ind_of_not bad,add_zero]
        exact deployed_grand_products prog sizes ha state edges rfl (fun h => bad (.inl h))
          (Nat.le_of_not_gt (fun h => bad (.inr h))) (pay ws) (unit ws)
  have cmp : mean P live ≤ mean P (fun p => ref p + eps + fee p) := by
    rw [projected live,projected (fun p => ref p + eps + fee p)]
    exact mean_le P fun p _ => pt p
  rw [shift] at cmp
  exact cmp.trans (add_le_add le_rfl (beta_risk w pos vs u answer nonce rest log room fresh size))

end AnnexC.GkrTransfer
