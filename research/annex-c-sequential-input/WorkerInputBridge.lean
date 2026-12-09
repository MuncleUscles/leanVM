import AuthenticatedInput
import VerifiedInputBundle

namespace AnnexC.InputPortBridge
open Finset Wave3.PCS LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open AnnexC.LinkedClaims
open AnnexC.ExactWidths (Channel)
open scoped Classical
local instance : Fact (Irreducible koalabearQuinticPoly) := ⟨quintic_irreducible⟩

private theorem weights (p : List F) (i : Nat) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeChallengeWeights.weight p i = NativeChallengeWeights.weight p i := by
  induction p generalizing i with
  | nil => rfl
  | cons r rs ih => simp only [B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeChallengeWeights.weight,NativeChallengeWeights.weight,ih]

private theorem evals (p : List F) (f : Nat → F) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeChallengeWeights.ev p f = NativeChallengeWeights.ev p f := by
  simp only [B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeChallengeWeights.ev,NativeChallengeWeights.ev,weights]

private theorem slots (s : F) (w : Nat → F) (o b : Nat) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputCells.slot s w o b = InputCells.slot s w o b := by
  simp only [B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputCells.slot,InputCells.slot,weights]

private theorem left (mu : Channel → F) (s : F) (w : Nat → F) (b : Nat) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.left mu s w b = InputTables.left mu s w b := by
  funext i; simp only [B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.left,InputTables.left,slots]
  rfl

private theorem right (P : Nat) (col : Nat → K) (pk : List F) (b : Nat) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.right P (fun i => (col i).lane) pk b = InputTables.right P col pk b := by
  funext i; simp only [B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.right,InputTables.right,evals]
  rfl

theorem scalar (P : Nat) (col : Nat → K) (pk : List F) (hp : pk.length=P) (s : F)
    (mu : Channel → F) (w : Nat → F) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeClaimValue.scalar (pk++[s]) P w mu
        (B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.Layout.inputState (P+4) (fun i => (col i).lane)) =
      NativeClaimValue.scalar (pk++[s]) P w mu (statesAt (P+4) col 12) := by
  rw [←B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.boolean_total P _ pk hp,←InputTables.boolean_total P _ pk hp]
  exact sum_congr rfl fun b _ => by rw [left,right]; rfl

private theorem sameChannel (mu : Channel → F) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.channel mu = InputTables.channel mu := rfl

private theorem sameSlice (col : Nat → K) (q : List F) (b : Nat) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.slice (fun i => (col i).lane) q b = InputTables.slice col q b := by
  apply evals

set_option maxHeartbeats 2000000 in
private theorem guard (col : Nat → K) (pk : List F) (s : F) (mu : Channel → F) (w : Nat → F)
    (send : AuthenticatedInput.Report) (offset : Nat) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.AuthenticatedInput.guard (fun i => (col i).lane) pk s mu w send offset =
      AuthenticatedInput.guard col pk s mu w send offset := by
  funext h v
  let low := ((h.drop offset).take 4)
  let slots := ((h.drop offset).drop 4)
  have weightEq (b : Nat) :
      B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeChallengeWeights.ev slots (fun o => B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputCells.slot s w o b) =
      NativeChallengeWeights.ev slots (fun o => InputCells.slot s w o b) := by
    rw [evals]; apply congrArg (NativeChallengeWeights.ev slots); funext o; exact InputPortBridge.slots ..
  have leftEq : B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeChallengeWeights.ev low (B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.channel mu) =
      NativeChallengeWeights.ev low (InputTables.channel mu) := (evals low _).trans (congrArg _ (sameChannel mu))
  have sliceEq := sameSlice col (low++(pk++slots))
  let reported := send h v
  let scale := NativeChallengeWeights.ev low (InputTables.channel mu)
  let weight := fun b => NativeChallengeWeights.ev slots (fun o => InputCells.slot s w o b)
  let truth := fun b => InputTables.slice col (low++(pk++slots)) b
  let accept := v=scale * ∑ b ∈ range 64, weight b * reported b ∧ ∀ b<64, reported b=truth b
  have eq : (v=B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeChallengeWeights.ev low (B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.channel mu) *
    ∑ b ∈ range 64, B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.NativeChallengeWeights.ev slots
      (fun o => B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputCells.slot s w o b) * reported b ∧
    ∀ b<64, reported b=B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.slice (fun i => (col i).lane) (low++(pk++slots)) b) ↔ accept := by
    simp only [leftEq,weightEq,sliceEq]; exact Iff.rfl
  by_cases ok : accept
  · exact (ite_eq_left (eq.mpr ok)).trans (ite_eq_left ok).symm
  · exact (ite_eq_right (fun yes => ok (eq.mp yes))).trans (ite_eq_right ok).symm

private theorem sameMean (f : Challenge.Native → ℚ) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.LinkedRound.mean f = LinkedRound.mean f := by
  have card : Fintype.card Challenge.Native = 2^128 := by
    rw [Fintype.card_prod]; simp only [Fintype.card_fin]; decide
  simp only [B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.LinkedRound.mean,LinkedRound.mean,card,Nat.cast_pow,Nat.cast_ofNat]

private theorem wire (v : F) (p : F × F) (r : F) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.QuadraticOpening.wireValue v p r = (QuadraticOpening.packet v p).eval r := by
  rw [←B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.QuadraticOpening.eval_packet]; rfl

private theorem run (msg : QuadraticOpening.Message) (test : BatchQuadratic.Guard) (n : Nat)
    (past : List F) (v : F) :
    B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.BatchQuadratic.run Challenge.encode msg test n past v =
      BatchQuadratic.run msg test n past v := by
  induction n generalizing past v with
  | zero => rfl
  | succ n ih =>
    simp only [B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.BatchQuadratic.run,BatchQuadratic.run,ih,wire,sameMean]

/-- Instantiates the worker-format proof on the real pinned column and the
quintic encoding, with the same game and carried scalar as the native proof. -/
theorem native (P : Nat) (col : Nat → K) (pk : List F) (hp : pk.length=P) (s : F)
    (mu : Channel → F) (w : Nat → F) (v : F) (past : List F)
    (msg : QuadraticOpening.Message) (send : AuthenticatedInput.Report)
    (wrong : v ≠ NativeClaimValue.scalar (pk++[s]) P w mu (statesAt (P+4) col 12)) :
    BatchQuadratic.run msg (AuthenticatedInput.guard col pk s mu w send past.length) (4+qkeccakSlotBits) past v
      ≤ 20/(2^128 : ℚ) := by
  have h := B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.AuthenticatedInput.bound Challenge.encode P (fun i => (col i).lane) pk hp s mu w
    v past msg send (by rwa [B_bd5ea7b8b634291aa43b3c01eeafa771c7e3a8e66ed440fed746ad2d216451eb.AnnexC.InputTables.carried_eq P _ pk hp,scalar P col pk hp])
  rw [guard,run] at h
  exact h

end AnnexC.InputPortBridge
