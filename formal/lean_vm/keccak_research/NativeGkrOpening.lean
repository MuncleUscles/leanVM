import NativeGkrBus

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

private abbrev beforeBus := 2^128 - 17
private noncomputable abbrev γ : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ 436

/-- Continue the real accepted opening with the observed answer and nonce. The
fingerprint uses the same permutation log. Only the GKR interpretation varies. -/
noncomputable def afterOpening (l : Layout) (idealGkr : Bool)
    (answer nonce : List E → KeccakState → Edges → E) (rest : List E)
    (pay : List E → List E → E × List E × List E → List E → ℝ≥0∞)
    (p : Option (List E × VerifierProgramState) × Edges) : ℝ≥0∞ :=
  p.1.elim 0 fun r =>
    let b := nonce r.1 r.2.sponge.state p.2
    let y := answer r.1 r.2.sponge.state p.2
    let G := verifyGkrGrandProducts (busLayout [0,l.logMemory,l.logBytecode] l.push).depth
    let P := (Compile.run perm (BusBeta.weightsPrefix (bits l)) {r.2 with stream:=y::b::rest}).run p.2
    mean P fun t => t.1.elim 0 fun v =>
      if idealGkr then ideal (pay r.1 v.1) G v.2.stream else real (pay r.1 v.1) G v.2 t.2

private theorem fees (n : Nat) (height : n+1 ≤ 30) :
    γ + 17 * repeatCharge (2^128) + ((n+1:Nat):ℝ≥0∞) * repeatCharge beforeBus ≤ (2:ℝ≥0∞)⁻¹ ^ 435 := by
  have small (a : Nat) (ha : a ≤ 2^128) : correction KeccakState a ≤ 2 := by
    rw [correction,state_count]
    have pos : 0 < (2^1600-a : Nat) := Nat.sub_pos_of_lt (ha.trans_lt (by decide))
    have nz : ((2^1600-a : Nat):ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) nz) (by finiteness)).mp
    simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    apply (div_le_iff₀ (by exact_mod_cast pos)).mpr
    exact_mod_cast (show 2^1600 ≤ 2*(2^1600 - a : Nat) from
      (show 2^1600 ≤ 2*(2^1600 - 2^128 : Nat) by decide).trans (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left ha _)))
  let charge := (2:ℝ≥0∞) * (((2^128+1:Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹^576)
  have bound (a : Nat) (ha : a ≤ 2^128) : repeatCharge a ≤ charge := by
    unfold repeatCharge charge
    exact mul_le_mul' (small a ha) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.add_le_add_right ha 1)) zero_le)
  calc
    _ ≤ γ+17*charge+30*charge := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (bound _ le_rfl) zero_le)) (mul_le_mul' (by exact_mod_cast height) (bound _ (by decide)))
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by dsimp [charge,γ]; finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by dsimp [charge,γ]; finiteness) (by dsimp [charge]; finiteness),
          ENNReal.toReal_add (by finiteness) (by dsimp [charge]; finiteness)]
      norm_num [γ,charge,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv]

/-- The bound starts at the OOD grind and uses one actual permutation through the
opening coordinates, observed OOD answer, bus grind, 16 weights, beta, and every
grand-product layer. Only the final phase is switched in the comparison. -/
theorem opening_through_gkr (prog : LeanIsaProgram) (sizes : Sizes) (ha : sizes.Admissible prog)
    (vs : VerifierProgramState) (u : KeccakState) (lo hi grind : E) (rest : List E)
    (answer nonce : List E → KeccakState → Edges → E) (log : Edges) (n : Nat)
    (height : (verifierLayout prog sizes).stackLog = n+1)
    (fresh : Common.forwardLookup log (nonceInput u lo hi grind) = none)
    (size : log.length+(n+1)+17 ≤ 2^128)
    (pay : List E → List E → E × List E × List E → List E → ℝ≥0∞)
    (unit : ∀ zs ws g xs, pay zs ws g xs ≤ 1) :
    let l := verifierLayout prog sizes
    let P := (Compile.run perm (prefixProgram l.stackLog)
      {vs with sponge := rootSponge u lo hi,stream:=grind::rest}).run log
    mean P (afterOpening l false answer nonce rest pay) ≤
      mean P (afterOpening l true answer nonce rest pay) + (2:ℝ≥0∞)⁻¹ ^ 435 := by
  dsimp only
  rw [height]
  let l := verifierLayout prog sizes
  let act := Compile.run perm (prefixProgram (n+1)) {vs with sponge:=rootSponge u lo hi,stream:=grind::rest}
  let P := act.run log
  let live := afterOpening l false answer nonce rest pay
  let ref := afterOpening l true answer nonce rest pay
  let fee := fun (p : Option (List E × VerifierProgramState) × Edges) =>
    p.1.elim 0 fun r => risk beforeBus p.2 r.2.sponge.state
  let c := γ + 17 * repeatCharge (2^128)
  have projected (f : Option (List E × VerifierProgramState) × Edges → ℝ≥0∞) :
      mean P f = mean P (fun z => f (cleaned z.1,z.2)) := by
    have eq := opening_clean vs u lo hi grind rest n
    change cleaned <$> act = act at eq
    calc
      _ = mean ((cleaned <$> act).run log) f := by rw [eq]
      _ = _ := by rw [StateT.run_map,mean_map']
  have cmp (p : Option (List E × VerifierProgramState) × Edges) :
      live (cleaned p.1,p.2) ≤ ref (cleaned p.1,p.2) + c + fee (cleaned p.1,p.2) := by
    obtain ⟨_|⟨zs,st⟩,edges⟩ := p
    · simp [live,ref,afterOpening,cleaned,fee]
    · let y := answer zs st.sponge.state edges
      let b := nonce zs st.sponge.state edges
      let B := (Compile.run perm (BusBeta.weightsPrefix (bits l))
        (fingerprintStart st st.sponge.state y b rest)).run edges
      let G := verifyGkrGrandProducts (busLayout [0,l.logMemory,l.logBytecode] l.push).depth
      let f := fun (p : Option (List E × VerifierProgramState) × Edges) =>
        p.1.elim 0 fun v => real (pay zs v.1) G v.2 p.2
      let g := fun (p : Option (List E × VerifierProgramState) × Edges) =>
        p.1.elim 0 fun v => ideal (pay zs v.1) G v.2.stream
      change mean B f ≤ mean B g + c + risk beforeBus edges st.sponge.state
      by_cases bad : sharedCap edges st.sponge.state ∨ beforeBus < edges.length
      · rw [risk,Rom.ind_of bad]
        apply le_trans _ le_add_self
        apply mean_cap
        rintro ⟨_|⟨ws,s'⟩,e⟩
        · exact zero_le_one
        · exact mean_cap _ _ 1 (paid_cap _ (unit zs ws))
      · rw [risk,Rom.ind_of_not bad,add_zero]
        have fr : Common.forwardLookup edges (busInput st.sponge.state y b) = none :=
          Classical.byContradiction fun no => bad (.inl (bus_cached _ _ _ _ no))
        have len : edges.length ≤ beforeBus := Nat.le_of_not_gt (fun h => bad (.inr h))
        have bound := bus_through_gkr prog sizes ha st st.sponge.state y b rest edges fr
          (by dsimp [beforeBus] at len; omega) (pay zs) (unit zs)
        change mean B f ≤ mean B g + γ + 17 * repeatCharge (2^128) at bound
        exact bound.trans_eq (add_assoc ..)
  have compare : mean P live ≤ mean P (fun z => ref z + c + fee z) := by
    rw [projected live,projected (fun z => ref z+c+fee z)]
    exact mean_le P fun z _ => cmp z
  have aff : mean P (fun z => ref z+c+fee z) = mean P ref+c+mean P fee := by
    unfold mean
    simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]
  have room : beforeBus < population KeccakState := by rw [state_count]; decide
  have cost := opening_risk vs u lo hi grind rest n log beforeBus room fresh (by dsimp [beforeBus]; omega)
  have small : n+1 ≤ 30 := height ▸ (stackLog_verifierLayout prog sizes ▸ ha.2.2.2)
  apply compare.trans
  rw [aff,add_assoc]
  exact add_le_add le_rfl ((add_le_add (le_refl c) cost).trans (fees n small))

end AnnexC.GkrTransfer
