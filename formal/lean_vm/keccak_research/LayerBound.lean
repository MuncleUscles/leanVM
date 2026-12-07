module

public import InteractiveBudget
public import LeanVM.Protocol.Keccak.Gkr

/-! Public-coin error accounting for Annex C's original verifier program.
Each native prover message sees the entire preceding transcript. -/

@[expose] public section
namespace AnnexC.LayerBound

open AnnexC.Interactive
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open scoped ENNReal

private theorem round_budget (count : Nat) (hc : 2 ≤ count) (v : E) (mode : Option E) (A : Prop) :
    Budget (sumcheckRoundPoly count v mode) A
      (fun m => m.length = count ∧ RoundSplit mode v (polyEval m 0) (polyEval m 1)) (fun _ => A) 0 := by
  cases mode with
  | none =>
    exact (budget_read A).bind fun c _ => (budget_readN A (count-2)).bind fun tail ht =>
      (budget_grind _ A).bind fun _ _ => budget_ret _ _ _
        ⟨by simp only [List.length_cons]; omega, split_none c v tail⟩ id
  | some a =>
    exact (budget_readN A (count-1)).bind fun tail ht =>
      (budget_grind _ A).bind fun _ _ => budget_ret _ _ _
        ⟨by simp only [List.length_cons]; omega, split_some a v tail⟩ id

def Family (d : Nat) (modes : List (Option E)) (F : List E → E) : Prop :=
  ∀ acc, (h : acc.length < modes.length) →
    PolyLE d (fun x => F (acc ++ [x])) ∧
      RoundSplit modes[acc.length] (F acc) (F (acc ++ [0])) (F (acc ++ [1]))

private theorem split_unique {mode : Option E} {a b v0 v1 : E}
    (ha : RoundSplit mode a v0 v1) (hb : RoundSplit mode b v0 v1) : a = b := by
  cases mode <;> exact ha.symm.trans hb

theorem sumcheck_budget (count : Nat) (hc : 2 ≤ count) (modes : List (Option E))
    (F : List E → E) (family : Family (count-1) modes F) :
    ∀ (ms : List (Option E)) (acc : List E) (v : E), ms = modes.drop acc.length →
      Budget (sumcheck v count ms) (v = F acc) (fun r => r.1.length = ms.length)
        (fun r => r.2 = F (acc ++ r.1)) ((count-1)*ms.length)
  | [], acc, v, _ => by
    simpa only [sumcheck, VerifierProgram.pure_eq, List.length_nil, Nat.mul_zero] using
      (budget_ret (([] : List E),v) (fun r => r.1.length = 0)
        (fun r => r.2 = F (acc ++ r.1)) rfl (by simp))
  | mode :: ms, acc, v, remaining => by
    have hlt : acc.length < modes.length := by
      by_contra! h
      rw [List.drop_eq_nil_of_le h] at remaining
      exact List.cons_ne_nil _ _ remaining
    have head : mode = modes[acc.length] := by
      have h := congrArg List.head? remaining
      simpa only [List.head?_cons, List.head?_drop, List.getElem?_eq_getElem hlt, Option.some.injEq] using h
    have honest := (family acc hlt).2
    rw [← head] at honest
    let agrees := fun (m : List E) => ∀ x, polyEval m x = F (acc ++ [x])
    have round := (round_budget count hc v mode (v = F acc)).change
      id (fun m h => h) (fun m hm (all : agrees m) => by
        have wire := hm.2
        rw [all, all] at wire
        exact split_unique wire honest)
    rw [show (count-1)*(mode::ms).length = 0 + ((count-1) + ((count-1)*ms.length + 0)) by
      simp only [List.length_cons, Nat.mul_succ, Nat.zero_add, Nat.add_zero]; omega]
    simp only [sumcheck, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    apply round.bind
    intro m hm
    apply (budget_sample (fun x => polyEval m x = F (acc ++ [x])) (count-1) ?_).bind
    · intro x _
      have tail : ms = modes.drop (acc ++ [x]).length := by
        rw [List.length_append, List.length_singleton, ← List.drop_drop, ← remaining]
        rfl
      apply (sumcheck_budget count hc modes F family ms (acc ++ [x]) (polyEval m x) tail).bind
      intro res hres
      exact budget_ret (x :: res.1,res.2) _ _ (by simpa using hres)
        (by simp only [List.append_assoc, List.singleton_append]; exact id)
    · intro bad
      have bound := msg_escape (msg := m) (d := count-1) (by rw [hm.1])
        (family acc hlt).1 bad (fun _ => 1) (PolyLE.const 0 1) ⟨0, one_ne_zero⟩
      simpa only [one_mul, Nat.add_zero] using bound

private theorem packed_budget (T : States) (P : Nat) (s : E) (w r : List E)
    (hr : r.length = P+1) (v : E) :
    Budget (keccakPackRounds r v) (v = (Gpoly T P r w).eval s)
      (fun p => p.2.length = P+1) (fun p => p.1 = gt T P s w p.2) (2*(P+1)) := by
  have family : Family 2 (r.map some) (FP T P s w r) := by
    intro acc h
    have ha : acc.length < r.length := by simpa using h
    have parts := FP_eqFamily P s w (fun _ : Unit => T) r hr () acc ha
    exact ⟨parts.1, by simpa only [List.getElem_map, RoundSplit] using parts.2.symm⟩
  have rounds := sumcheck_budget 3 (by decide) (r.map some) _ family (r.map some) [] v rfl
  have swaps : keccakPackRounds r v = (sumcheck v 3 (r.map some)).bind
      (fun p => VerifierProgram.ret (p.2,p.1)) := by
    rw [sumcheck_eq_keccakPackRounds, VerifierProgram.bind_assoc]
    exact (VerifierProgram.bind_ret _).symm
  rw [swaps, show 2*(P+1) = ((3-1)*(r.map some).length)+0 by simp [hr]]
  apply (rounds.change (by rw [FP_nil]; exact id) (fun _ h => h) (fun _ _ h => h)).bind
  intro res h
  have hr' : res.1.length = P+1 := by simpa only [List.length_map,hr] using h
  exact budget_ret (res.2,res.1) _ _ hr' (by simp only [List.nil_append, FP_full _ _ _ _ _ _ hr hr']; exact id)

private theorem position_budget (T : States) (P : Nat) (s : E) (w c : List E) (v : E) :
    Budget (sumcheck v 4 (List.replicate keccakLocalBits none)) (v = gt T P s w c)
      (fun p => p.1.length = 11) (fun p => p.2 = phi T P s w c p.1) 33 := by
  have family : Family 3 (List.replicate 11 none) (FX T P s w c) := by
    intro acc h
    have ha : acc.length < 11 := by simpa only [List.length_replicate] using h
    have parts := FX_plainFamily P s w (fun _ : Unit => T) c () acc ha
    exact ⟨parts.1, by simpa only [List.getElem_replicate, RoundSplit] using parts.2.symm⟩
  have rounds := sumcheck_budget 4 (by decide) (List.replicate 11 none) _ family
    (List.replicate 11 none) [] v rfl
  apply rounds.change
  · rw [FX_nil]; exact id
  · intro p h; simpa only [List.length_replicate] using h
  · intro p h
    have hp : p.1.length = 11 := by simpa only [List.length_replicate] using h
    simp only [List.nil_append, FX_full _ _ _ _ _ _ hp]
    exact id

private theorem tail_budget (T : States) (P : Nat) (claim : KeccakClaim) (hs : ClaimShape P claim)
    (s : E) (res : E × List E) (hr : res.2.length = P+1)
    (res2 : List E × E) (hL : res2.1.length = 11) :
    Budget (layerTail claim s res res2) (res2.2 = phi T P s claim.weights res.2 res2.1)
      (ClaimShape P) (ClaimTrue T P) 2 := by
  simp only [layerTail, VerifierProgram.bind_eq]
  change Budget _ _ _ _ (0+(0+(0+(2+0))))
  apply (budget_readN _ 3).bind
  intro t _
  let a := fun k => Tk T P s res.2 k res2.1
  let triple := t.getD 0 0 = a 0 ∧ t.getD 1 0 = a 1 ∧ t.getD 2 0 = a 2
  apply (budget_require _ (fun check (ht : triple) =>
    final_check T P s claim.weights res.2 res2.1 res2.2 t hL hs.2.2 ht check)).bind
  intro _ _
  apply (budget_grind _ triple).bind
  intro _ _
  apply (budget_sample _ 2 (quad_escape (t0 := t.getD 0 0) (t1 := t.getD 1 0)
    (t2 := t.getD 2 0) (a0 := a 0) (a1 := a 1) (a2 := a 2))).bind
  intro beta _
  exact budget_ret _ _ _ ⟨keccakInstanceWeights_length s,hr,keccakLinearTranspose_length _⟩
    (fun h => h.trans (batch_eq T P s res.2 res2.1 hL beta).symm)

/-- The suffix after the pack and segment result, combining the eleven position
rounds with the final three evaluations and batching challenge. -/
theorem after_pack_budget (T : States) (P : Nat) (claim : KeccakClaim) (hs : ClaimShape P claim)
    (s : E) (r : E × List E) (len : r.2.length = P+1) :
    Budget ((sumcheck r.1 4 (List.replicate keccakLocalBits none)).bind (layerTail claim s r))
      (r.1 = gt T P s claim.weights r.2) (ClaimShape P) (ClaimTrue T P) 35 :=
  (position_budget T P s claim.weights r.2 r.1).bind (fun r' h => tail_budget T P claim hs s r len r' h)

/-- Fixed native state table, with all normalized and plain rounds and the terminal
batch challenge. P is the log number of 16-instance packs. -/
theorem layer_budget (T : States) (step P : Nat) (claim : KeccakClaim) (hs : ClaimShape P claim) :
    Budget (verifyKeccakLayer (P+4) step claim) (ClaimTrue (afterRound T step) P claim)
      (ClaimShape P) (ClaimTrue T P) (2*(P+4)+75) := by
  rw [verifyKeccakLayer_eq, layerProg,
    show 2*(P+4)+75 = 0+(0+(0+(46+(2*(P+1)+(33+2))))) by omega]
  apply (budget_readN _ productBits).bind
  intro product hp
  let G := Gpoly T P claim.point claim.weights
  let good := ∀ i < 47, product.getD i 0 = G.coeff i
  apply (budget_require _ (fun check (hg : good) => product_check T step P claim hs product hg check)).bind
  intro _ _
  apply (budget_grind _ good).bind
  intro _ _
  apply (budget_sample _ 46 (s_escape hp (natDegree_Gpoly _ _ _ _))).bind
  intro s _
  apply (packed_budget T P s claim.weights claim.point hs.2.1 _).bind
  intro res hr
  apply (position_budget T P s claim.weights res.2 res.1).bind
  intro res2 hL
  exact tail_budget T P claim hs s res hr res2 hL

theorem layers_budget (P : Nat) (col : Nat → K) :
    ∀ (n d : Nat), d+n = 12 → ∀ (c : KeccakClaim), ClaimShape P c →
      Budget (keccakLayers (P+4) (List.range' d n) c) (ClaimTrue (statesAt (P+4) col d) P c)
        (ClaimShape P) (ClaimTrue (statesAt (P+4) col 12) P) (n*(2*(P+4)+75))
  | 0, d, hd, c, hs => by
    have hd' : d = 12 := by omega
    subst d
    simpa only [Nat.zero_mul, List.range'_zero, keccakLayers, VerifierProgram.pure_eq] using
      budget_ret c (ClaimShape P) (ClaimTrue (statesAt (P+4) col 12) P) hs id
  | n+1, d, hd, c, hs => by
    rw [Nat.succ_mul, Nat.add_comm (n*_), List.range'_succ, keccakLayers]
    apply ((layer_budget (statesAt (P+4) col (d+1)) d P c hs).change
      (claimTrue_round (P+4) col (by omega) P c).2 (fun _ h => h) (fun _ _ h => h)).bind
    exact fun next hnext => layers_budget P col n (d+1) (by omega) next hnext

/-- Error over the original twelve-layer program, covering the two 12-round
segments together, with an arbitrary adaptive prover and fresh uniform samples. -/
theorem all_layers_soundness (P : Nat) (col : Nat → K) (c : KeccakClaim) (hs : ClaimShape P c)
    (S : Strategy) (history : List Ev) (bad : ¬ ClaimTrue (statesAt (P+4) col 0) P c) :
    expect S (keccakLayers (P+4) (List.range 12) c) history
      (fun next _ => indE (ClaimTrue (statesAt (P+4) col 12) P next)) ≤
      (12 * (2*((P+4 : Nat) : ℝ≥0∞)+75)) / 2^128 := by
  have bound := (layers_budget P col 12 0 rfl c hs).probability S history bad
  simpa only [List.range_eq_range', errE, card_E, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv] using bound

end AnnexC.LayerBound
