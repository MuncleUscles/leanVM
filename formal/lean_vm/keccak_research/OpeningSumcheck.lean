import PortableVerifier
import CreditedRound
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The two consecutive plain quadratic sumchecks in leanVM@d3228718,
formal/Statement/Verifier/Keccak.lean:163-175,209-214. Their ten draws are
independently uniform in the native binary extension field. A prover's two
transmitted coefficients can depend on the complete previous challenge prefix.
The terminal event additionally requires agreement with the honest folded row. -/
namespace AnnexC.OpeningSumcheck

open Finset Polynomial
variable {F : Type} [Field F]

/-- At count 3, the plain compressed polynomial has coefficients
[constant, claim + quadratic, quadratic]; the scalar messages precede the draw. -/
def packetEval (packet : F × F) (claim r : F) : F :=
  AnnexCTranscript.polyEval [packet.1, claim + packet.2, packet.2] r

private noncomputable def packetPoly (packet : F × F) (claim : F) : F[X] :=
  C packet.1 + (C (claim + packet.2) + C packet.2 * X) * X

private theorem packet_eq (p : F × F) (c r : F) :
    (packetPoly p c).eval r = packetEval p c r := by
  simp [packetPoly,packetEval,AnnexCTranscript.polyEval]; ring

private theorem degree (p : F × F) (c : F) : (packetPoly p c).natDegree ≤ 2 := by
  unfold packetPoly
  compute_degree

private theorem endpoints [CharP F 2] (p : F × F) (c : F) :
    (packetPoly p c).eval 0 + (packetPoly p c).eval 1 = c := by
  simp only [packetPoly,eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero,mul_one]
  calc p.1 + (p.1 + ((c + p.2) + p.2)) = (p.1+p.1) + c + (p.2+p.2) := by abel
       _ = c := by simp [CharTwo.add_self_eq_zero]

variable [Fintype F] [DecidableEq F]

/-- Number of possibilities for the next field draw, with the probability
over that draw accounted for exactly as a rational. -/
private theorem escape [CharP F 2] (p : F × F) (c v : F) (H : F[X])
    (hd : H.natDegree ≤ 2) (split : H.eval 0 + H.eval 1 = v) (bad : c ≠ v) :
    (((univ : Finset F).filter fun r => packetEval p c r = H.eval r).card : ℚ) /
      Fintype.card F ≤ 2 / (Fintype.card F : ℚ) := by
  have ne : packetPoly p c ≠ H := by
    intro same
    exact bad ((endpoints p c).symm.trans (same ▸ split))
  simpa only [packet_eq,Finset.card_univ,Nat.cast_ofNat] using
    B_430f23ffaed4acd191f1798bb333ac894540425d00151a3a0544828d8f88c835.Contribution.result
      2 (packetPoly p c) H (degree p c) hd ne univ Finset.univ_nonempty

/-- Average a terminal payoff along the actual compressed coefficient updates.
The message function can use every earlier draw and the current claim. -/
noncomputable def average (message : List F → F → F × F) (terminal : List F → F → ℚ) :
    Nat → List F → F → ℚ
  | 0, past, c => terminal past c
  | n+1, past, c =>
    (∑ r : F, average message terminal n (past ++ [r]) (packetEval (message past c) c r)) / Fintype.card F

omit [DecidableEq F] in
theorem average_mono_at (message : List F → F → F × F) (left right : List F → F → ℚ)
    (n : Nat) (past : List F) (c : F) (limit : Nat) (size : past.length+n=limit)
    (ends : ∀ p c, p.length=limit → left p c ≤ right p c) :
    average message left n past c ≤ average message right n past c := by
  induction n generalizing past c with
  | zero => exact ends _ _ (by omega)
  | succ n ih =>
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro r _
    exact ih _ _ (by simp; omega)

omit [DecidableEq F] in
private theorem cap (message : List F → F → F × F) (terminal : List F → F → ℚ)
    (bound : ∀ p c, terminal p c ≤ 1) (n : Nat) (past : List F) (c : F) :
    average message terminal n past c ≤ 1 := by
  have qpos : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  induction n generalizing past c with
  | zero => exact bound past c
  | succ n ih =>
    apply (div_le_iff₀ qpos).mpr
    simpa using (Finset.sum_le_sum (s := (univ : Finset F)) (g := fun _ => (1:ℚ))
      (fun r _ => ih (past ++ [r]) (packetEval (message past c) c r)))

private theorem many [CharP F 2] (message : List F → F → F × F) (terminal : List F → F → ℚ)
    (truth : List F → F) (limit : Nat) (H : List F → F[X])
    (honest : ∀ p : List F, p.length < limit →
      (H p).natDegree ≤ 2 ∧ (H p).eval 0 + (H p).eval 1 = truth p ∧
        ∀ r, (H p).eval r = truth (p ++ [r]))
    (bound : ∀ p c, terminal p c ≤ 1)
    (ends : ∀ p c, p.length = limit → c ≠ truth p → terminal p c ≤ 0)
    (n : Nat) (past : List F) (c : F) (size : past.length+n=limit) (bad : c ≠ truth past) :
    average message terminal n past c ≤ (2*n : ℚ) / Fintype.card F := by
  have qpos : (0 : ℚ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  induction n generalizing past c with
  | zero => simpa [average] using ends past c (by omega) bad
  | succ n ih =>
    obtain ⟨hd,hs,hn⟩ := honest past (by omega)
    let hit := fun r => packetEval (message past c) c r = (H past).eval r
    let B : ℚ := (2*n : ℚ) / Fintype.card F
    have Bpos : 0 ≤ B := by dsimp [B]; positivity
    have each (r : F) : average message terminal n (past++[r]) (packetEval (message past c) c r) ≤
        B + if hit r then 1 else 0 := by
      by_cases good : hit r
      · rw [ite_eq_left good]
        exact (cap message terminal bound ..).trans (by linarith)
      · rw [ite_eq_right good,add_zero]
        exact ih _ _ (by simp; omega) (by rwa [← hn])
    have total := Finset.sum_le_sum (s := (univ : Finset F)) (fun r _ => each r)
    have count : (∑ r : F, (if hit r then (1:ℚ) else 0)) = ((univ.filter hit).card : ℚ) := by
      rw [← Finset.sum_filter]; simp
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,count] at total
    have small := escape (message past c) c (truth past) (H past) hd hs bad
    change ((univ.filter hit).card : ℚ) / Fintype.card F ≤ 2 / (Fintype.card F : ℚ) at small
    have boundHits := (div_le_div_iff_of_pos_right qpos).mp small
    apply (div_le_iff₀ qpos).mpr
    rw [div_mul_cancel₀ _ (ne_of_gt qpos)]
    have cancel : (Fintype.card F : ℚ)*B = 2*n := by
      dsimp [B]; rw [mul_comm,div_mul_cancel₀ _ (ne_of_gt qpos)]
    rw [cancel] at total
    push_cast
    linarith

/-- The selected opening consumes all its messages and satisfies its guard.
The other conjunct is the relation to the fixed column's honest terminal value. -/
noncomputable def payoff (truth scale : List F → F) (row slices : List F → List F)
    (tape rest : List F → List (Option F)) (past : List F) (c : F) : ℚ :=
  if AnnexCTranscript.decodeOpening (scale past) (row past) c (tape past) = some (slices past,rest past)
      ∧ scale past * AnnexCTranscript.dot (row past) (slices past) = truth past then 1 else 0

theorem input_opening_bound [CharP F 2] (message : List F → F → F × F)
    (truth scale : List F → F) (row slices : List F → List F) (tape rest : List F → List (Option F))
    (H : List F → F[X]) (initial : F) (bad : initial ≠ truth [])
    (honest : ∀ p : List F, p.length < 10 →
      (H p).natDegree ≤ 2 ∧ (H p).eval 0 + (H p).eval 1 = truth p ∧
        ∀ r, (H p).eval r = truth (p ++ [r])) :
    average message (payoff truth scale row slices tape rest) 10 [] initial ≤
      20 / (Fintype.card F : ℚ) := by
  rw [show (20 : ℚ) = 2 * ((10 : Nat) : ℚ) by norm_num]
  apply many message _ truth 10 H honest _ _ 10 [] initial rfl bad
  · intro p c
    unfold payoff
    split <;> norm_num
  · intro p c _ unequal
    unfold payoff
    split
    · rename_i h
      have actual := (AnnexCTranscript.decode_opening_iff ..).mp h.1
      exact False.elim (unequal (actual.2.2.symm.trans h.2))
    · exact le_rfl

end AnnexC.OpeningSumcheck
