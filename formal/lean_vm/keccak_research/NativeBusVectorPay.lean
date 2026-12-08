import NativeBusVectorInterp
namespace AnnexC.BusVector
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection AnnexC.RootSoundness
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

def weightsPrefix (width : Nat) := VerifierProgram.readScalar.bind (fun _ => grid width 16)

noncomputable def weightsPay (vs : VerifierProgramState) (log : Edges) (y b : E) (width : Nat)
    (pay : List E → ℝ≥0∞) :=
  mean ((Compile.run perm (weightsPrefix width) {vs with stream:=y::b::vs.stream}).run log)
    (fun p => p.1.elim 0 (fun r => pay r.1))

theorem pay_eq (vs : VerifierProgramState) (log : Edges) (u : KeccakState)
    (y b : E) (width : Nat) (pos : width ≠ 0) (pay : List E → ℝ≥0∞) :
    weightsPay {vs with sponge := clean u} log y b width pay =
    blockMean 15 log (busInput u y b) (fun v cs => Rom.ind (powOk width (Keccak.lane v 2) = true) * pay cs) := by
  let sp : Sponge := ⟨u,[(y,dsObserve)],none⟩
  let atNonce := {vs with sponge:=sp,stream:=b::vs.stream}
  have cut : Compile.run perm (weightsPrefix width) {vs with sponge:=clean u,stream:=y::b::vs.stream} =
      Compile.run perm (grid width 16) atNonce := by
    simp [weightsPrefix,VerifierProgram.readScalar,VerifierProgram.bind,Compile.run,Compile.absorb,clean,sp,atNonce,rateScalars]
  unfold weightsPay
  rw [cut,width_attempt width pos atNonce b vs.stream rfl rfl 15 log pay]
  unfold attempt
  rw [source_group]
  simp only [atNonce,sp,Compile.absorb,List.length_cons,List.length_nil,rateScalars,ite_eq_right (by decide : (1:Nat) ≠ 4),pure_bind,StateT.run_bind,StateT.run_pure,mean_seq,mean_ret]
  rfl

theorem pay_bound (vs : VerifierProgramState) (log : Edges) (u : KeccakState) (y b : E)
    (width H : Nat) (pos : width ≠ 0) (capBits : width ≤ 64) (room : H+15 < population KeccakState)
    (pay : List E → ℝ≥0∞) (one : ∀ cs, pay cs ≤ 1) :
    weightsPay {vs with sponge:=clean u} log y b width pay ≤
      correction KeccakState (H+15)^16 * (2:ℝ≥0∞)⁻¹ ^ width * uniformPoint 16 pay +
      15 * repeatCharge (H+15) + risk H log u := by
  rw [pay_eq vs log u y b width pos pay]
  by_cases bad : sharedCap log u ∨ H < log.length
  · rw [risk,Rom.ind_of bad]
    apply le_trans _ le_add_self
    exact mean_cap _ _ 1 fun p => (mul_le_mul' (Rom.ind_le_one _) (one _)).trans_eq (one_mul 1)
  · have size : log.length ≤ H := Nat.le_of_not_gt (fun hn => bad (.inr hn))
    have fresh : Common.forwardLookup log (busInput u y b) = none :=
      Classical.byContradiction fun no => bad (.inl (bus_cached log u y b no))
    rw [risk,Rom.ind_of_not bad,add_zero,mul_assoc]
    exact block_bound width 15 capBits log (busInput u y b) pay one fresh (by omega) room

end AnnexC.BusVector
