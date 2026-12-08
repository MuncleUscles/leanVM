import NativeGkrPowFloor

namespace AnnexC.GkrTransfer.Pow.Charged
open AnnexC.GkrTransfer
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakGkr
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

private def takesWord : Ev → Bool
  | .read _ | .grind _ => true
  | _ => false

private def used (h : List Ev) : Nat := h.countP takesWord

private def fromTape (S : Strategy) (tape : List E) (base : Nat) : Strategy :=
  {S with msg := fun h => (tape.drop (used h - base)).headD 0}

private theorem nextWord {A : Type} (tape : List A) (n : Nat) :
    tape.drop (n+1) = (tape.drop n).tail := by
  induction n generalizing tape with
  | zero => cases tape <;> rfl
  | succ n ih => cases tape with
    | nil => simp
    | cons x xs => simpa only [List.drop_succ_cons] using ih xs

private theorem cached_avg {A : Type} (pay : A → List E → ℝ≥0∞)
    (k : VerifierProgram A) (xs : List E) (next : k.StartsSample (fun _ => False)) :
    avgE (fun c => idealPow pay k xs (some c)) = idealPow pay k xs none := by
  cases k with
  | sample => rfl
  | ret | fail | read | grind | commit | query => exact next.elim

private theorem factor (c : ℝ≥0∞) (f : E → ℝ≥0∞) : avgE (fun x => c*f x) = c*avgE f := by
  unfold avgE
  rw [←Finset.mul_sum]
  ac_rfl

/-- The nonces occupy tape positions. Only a fresh field challenge contributes
randomness in the interactive game, including the sample just after a grind. -/
private theorem tape_bound {A : Type} (S : Strategy) (pay : A → ℝ≥0∞) (tape : List E) (base : Nat)
    (p : VerifierProgram A) (w : Nat) (floor : GrindFloor p w) (allowed : WithGrind p)
    (moves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) p)
    (h : List Ev) (begun : base ≤ used h) :
    idealPow (fun a _ => pay a) p (tape.drop (used h-base)) none ≤
      (2:ℝ≥0∞)⁻¹^w * expect (fromTape S tape base) p h (fun a _ => pay a) := by
  induction p generalizing w h with
  | ret x => change w=0 at floor; subst w; simp only [pow_zero,one_mul]; exact le_rfl
  | fail => exact zero_le
  | commit | query => exact allowed.elim
  | sample k ih =>
    change avgE _ ≤ _ * avgE _
    rw [←factor]
    apply avgE_mono
    intro x
    have same : used (h++[.sample x]) = used h := by simp [used,takesWord,List.countP_append]
    have q := ih x w (floor x) (allowed x) (moves x) (h++[.sample x]) (by omega)
    rw [same] at q
    exact q
  | read k ih =>
    cases t : tape.drop (used h-base) with
    | nil => exact zero_le
    | cons x xs =>
      have chosen : (fromTape S tape base).msg h = x := by
        change (tape.drop (used h-base)).headD 0 = x
        rw [t]; rfl
      change _ ≤ _ * expect _ (k ((fromTape S tape base).msg h)) (h++[.read ((fromTape S tape base).msg h)]) _
      rw [chosen]
      have count : used (h++[.read x]) = used h + 1 := by simp [used,takesWord,List.countP_append]
      have next : used (h++[.read x])-base = used h-base+1 := by omega
      have tail := ih x w (floor x) (allowed x) (moves x) (h++[.read x]) (by omega)
      rwa [next,nextWord,t,List.tail_cons] at tail
  | grind b k ih =>
    cases t : tape.drop (used h-base) with
    | nil => exact zero_le
    | cons nonce xs =>
      change (2:ℝ≥0∞)⁻¹^b * avgE _ ≤ _
      rw [cached_avg _ _ _ moves.2.1]
      obtain ⟨m,le,rest⟩ := floor
      have count : used (h++[.grind b]) = used h + 1 := by simp [used,takesWord,List.countP_append]
      have next : used (h++[.grind b])-base = used h-base+1 := by omega
      have tail := ih m rest allowed.2 moves.2.2 (h++[.grind b]) (by omega)
      rw [next,nextWord,t,List.tail_cons] at tail
      apply (mul_le_mul_of_nonneg_left tail zero_le).trans
      rw [←mul_assoc,←pow_add]
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact pow_le_pow_of_le_one zero_le (ENNReal.inv_le_one.mpr one_le_two) le

attribute [local irreducible] verifyKeccak
open AnnexC.Native LeanVM.Protocol.KeccakHash

/-- At a fresh entry, sample the instance coordinates on the same permutation as
the complete pinned Keccak verifier. The fixed candidate column and claimed
output table reconstruct a padded Ethereum message with an incorrect digest.
Success requires both final openings to be true for that same column. -/
theorem wrong_padded_digest_36 (P : Nat) (admitted : P+4 ≤ 23) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (s : VerifierProgramState) (log : Edges)
    (ground : s.sponge.ground = none) (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (S : Strategy) (h : List Ev) :
    let V := (VerifierProgram.sampleChallenges (P+4)).bind (fun inst =>
      verifyKeccak (P+4) inst (reported (P+4) out inst))
    real (fun r _ => indE (openings (P+4) col r)) V s log ≤
      (2:ℝ≥0∞)⁻¹ ^ 153 := by
  let V := (VerifierProgram.sampleChallenges (P+4)).bind (fun inst =>
    verifyKeccak (P+4) inst (reported (P+4) out inst))
  let pay := fun r => indE (openings (P+4) col r)
  have noOpen : LeanVM.Wire.NoOpen V := LeanVM.Wire.NoOpen.bind (LeanVM.Wire.noOpen_sampleN (P+4))
    fun _ => LeanVM.Wire.noOpen_verifyKeccak _ _ _
  have moves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) V :=
    Moves.seq' (Moves.sampleN (P+4)) fun inst _ => moves_verifyKeccak_le (B:=64) (by decide)
      (P+4) inst (reported (P+4) out inst)
  have only := allowed V ((LeanVM.Wire.noOpen_iff V).mp noOpen) moves
  have cost : VerifierProgram.CostLE 0 V (4*(P+4)+NativeQueryBudget.reductionCost 27) := by
    apply VerifierProgram.Costs.seq (VerifierProgram.Costs.sampleN (P+4)) _ (by omega)
    intro pt plen
    rw [show 4*(P+4)+NativeQueryBudget.reductionCost 27-4*(P+4) = NativeQueryBudget.reductionCost 27 by omega]
    exact NativeQueryBudget.verifyReduction (height:=0) _ _ _ (by omega)
  have cap : 4*(P+4)+NativeQueryBudget.reductionCost 27 ≤ 16384 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 admitted) _).trans (by decide)
  have changeGame := phase V only _ cost cap s log fresh length (fun r _ => pay r) (fun _ _ => indE_le_one _)
  rw [ground] at changeGame
  have pre : GrindFloor V 36 := by
    simpa only [V,VerifierProgram.bind_eq,Nat.zero_add] using floor_add (floor_zero (VerifierProgram.sampleChallenges (P+4)))
      (fun pt => keccak_floor (P+4) pt (reported (P+4) out pt))
  have bridge := tape_bound S pay s.stream (used h) V 36 pre only moves h le_rfl
  rw [Nat.sub_self,List.drop_zero] at bridge
  have estimate := wrong_digest_bound P col out path replay wrong (fromTape S s.stream (used h)) h
  have numeric : (25*((P+4:Nat):ℝ≥0∞)+938) / 2^128 ≤ 1513 / (2:ℝ≥0∞)^128 := by
    apply ENNReal.div_le_div_right
    exact_mod_cast (show 25*(P+4)+938 ≤ 1513 by omega)
  have summed := changeGame.trans (add_le_add (bridge.trans (mul_le_mul_of_nonneg_left
    (estimate.trans numeric) zero_le)) le_rfl)
  apply summed.trans
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_inv,ENNReal.toReal_pow]

end AnnexC.GkrTransfer.Pow.Charged
