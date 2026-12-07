module

public import LayerBound
public import NativeBinding

/-! Fixed-candidate, interactive soundness through the actual Annex C verifier.
The two returned opening relations must hold for the same fixed native column.
The preceding instance challenges are sampled explicitly. -/

@[expose] public section
namespace AnnexC.VerifierBound

open AnnexC.Interactive AnnexC.LayerBound AnnexC.Native
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open scoped ENNReal

abbrev Result := List ColumnClaim × List E × List E

def openings (h : Nat) (col : Nat → K) (r : Result) : Prop :=
  (∀ c ∈ r.1, colTrue h col c) ∧ slicesTrue h col r.2.1 r.2.2

private theorem quadratics (n : Nat) (F : List E → E) (family : PlainFamily (fun _ : Unit => F) 2 n)
    (v : E) : Budget (sumcheck v 3 (List.replicate n none)) (v = F [])
      (fun p => p.1.length = n) (fun p => p.2 = F p.1) (2*n) := by
  have f : Family 2 (List.replicate n none) F := by
    intro acc h
    have a := family () acc (by simpa only [List.length_replicate] using h)
    exact ⟨a.1, by simpa only [List.getElem_replicate, RoundSplit] using a.2.symm⟩
  simpa only [List.length_replicate, List.nil_append] using
    sumcheck_budget 3 (by decide) (List.replicate n none) F f (List.replicate n none) [] v rfl

private theorem open_budget (h first count : Nat) (c : KeccakClaim) (F : List E → E)
    (family : PlainFamily (fun _ : Unit => F) 2 6) (v : E) :
    Budget (keccakOpen h c first count v) (v = F [])
      (fun p => p.1.length = 6 ∧ p.2.1 = (foldAll p.1 (keccakSlotWeights h c first count)).headD [])
      (fun p => p.2.2 = F p.1) 12 := by
  rw [keccakOpen_eq, qkeccakSlotBits_eq]
  apply (quadratics 6 F family v).bind (m := 0)
  intro p hp
  exact budget_ret _ _ _ ⟨hp,rfl⟩ id

/-- The input-opening guarantee needed after the middle-word opening. -/
def InputBudget (P : Nat) (col : Nat → K) : Prop :=
  ∀ (c : KeccakClaim), ClaimShape P c → ∀ outs : List ColumnClaim,
    Budget (inputTail (P+4) c outs) (ClaimTrue (statesAt (P+4) col 12) P c)
      (fun r => r.1 = outs) (fun r => slicesTrue (P+4) col r.2.1 r.2.2) 20

theorem input_budget (P : Nat) (col : Nat → K) (c : KeccakClaim) (hs : ClaimShape P c)
    (outs : List ColumnClaim) :
    Budget (inputTail (P+4) c outs) (ClaimTrue (statesAt (P+4) col 12) P c)
      (fun r => r.1 = outs) (fun r => slicesTrue (P+4) col r.2.1 r.2.2) 20 := by
  unfold inputTail
  change Budget _ _ _ _ (8+(12+(0+(0+0))))
  apply ((quadratics 4 _ (Fl_plainFamily P (fun _ : Unit => col) c) c.value).change
    (by rw [ClaimTrue, Fl_nil]; exact id) (fun _ h => h) (fun _ _ h => h)).bind
  intro y hy
  apply ((open_budget (P+4) 0 keccakSegments c _ (Fs_plainFamily P (fun _ : Unit => col) c y.1) y.2).change
    (by rw [Fs_nil P col c hs hy, Fl, cubeSum_full _ hy]; exact id)
    (fun _ h => h) (fun _ _ h => h)).bind
  intro x hx
  apply (budget_readN _ kBits).bind
  intro slices _
  apply (budget_require _ (fun check htrue => final_in P col c hs hy hx.1 x.2.2
    (low := y.1) (slot := x.1) (slices := slices) htrue (hx.2 ▸ check))).bind
  intro _ _
  exact budget_ret _ _ _ rfl (by simp only [Nat.add_sub_cancel]; exact id)

/-- Every fixed discrepant partial multilinear table costs at most one root per
sampled coordinate, even with continuations depending on the whole transcript. -/
theorem coordinate_budget (δ : Nat → E) (width : Nat) :
    ∀ (n : Nat) (pre : List E), pre.length+n ≤ width →
      Budget (VerifierProgram.sampleChallenges n) (ZeroOn δ pre width) (fun xs => xs.length = n)
        (fun xs => ZeroOn δ (pre ++ xs) width) n
  | 0, pre, _ => budget_ret [] _ _ rfl (by simp)
  | n+1, pre, h => by
    suffices B : Budget (VerifierProgram.sampleChallenges (n+1)) (ZeroOn δ pre width)
      (fun xs => xs.length = n+1) (fun xs => ZeroOn δ (pre ++ xs) width) (1+(n+0)) by
      simpa only [Nat.add_zero, Nat.add_comm 1 n] using B
    simp only [VerifierProgram.sampleChallenges, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    apply (budget_sample _ 1 (zeroOn_escape δ (show pre.length < width by omega))).bind
    intro x _
    apply (coordinate_budget δ width n (pre ++ [x]) (by simp; omega)).bind
    intro xs hx
    exact budget_ret (x::xs) _ _ (by simp [hx])
      (by simp only [List.append_assoc, List.singleton_append]; exact id)

private theorem shape_only {α : Type} {p : VerifierProgram α} {A : Prop}
    {shape good : α → Prop} {n : Nat} (rule : Budget p A shape good n) :
    Budget p True shape (fun _ => True) 0 := by
  intro S h pay b cap hcap limit
  have capOnly := rule S h pay cap cap hcap (fun x t hx =>
    ⟨(limit x t hx).1, fun _ => (limit x t hx).1⟩)
  exact ⟨capOnly.1, fun bad => (bad trivial).elim⟩

private theorem larger_budget {α : Type} {p : VerifierProgram α} {A : Prop}
    {shape good : α → Prop} {n m : Nat} (le : n ≤ m) (rule : Budget p A shape good n) :
    Budget p A shape good m := by
  intro S h pay b cap hcap limit
  have res := rule S h pay b cap hcap limit
  have inc : errE n ≤ errE m := mul_le_mul_of_nonneg_right (by exact_mod_cast le) zero_le
  exact ⟨res.1, fun bad => (res.2 bad).trans (add_le_add inc le_rfl)⟩

/-- The two openings following the native twelve-layer loop. The middle word
and the input slices refer to the same fixed column. -/
theorem exclusive_closing_budget (P : Nat) (col : Nat → K) (opening : InputBudget P col)
    (inst output : List E) (hi : inst.length = P+4)
    (segment lanes : List E) (hs : segment.length = 1) (hl : lanes.length = 5)
    (committed : E) (c : KeccakClaim) (hc : ClaimShape P c) :
    Budget ((keccakOpen (P+4) (firstClaim inst segment lanes output committed) 1 1 committed).bind fun x =>
      VerifierProgram.readScalar.bind fun word =>
      (VerifierProgram.require (x.2.1.headD 0 * word = x.2.2)).bind fun _ =>
      inputTail (P+4) c [⟨qkeccak,inst ++ x.1,word⟩])
      (ClaimTrue (statesAt (P+4) col 12) P c ∧ OpenTrue (P+4) col inst segment lanes committed)
      (fun _ => True) (openings (P+4) col) 20 := by
  let h := P+4
  let first := firstClaim inst segment lanes output committed
  let last := ClaimTrue (statesAt h col 12) P c
  have slot := open_budget h 1 1 first _ (Fo_plainFamily h (fun _ : Unit => col) inst segment lanes)
    committed
  by_cases trueLast : last
  · apply larger_budget (n := 12+(0+(0+0))) (by decide)
    apply ((slot.carry last).change (fun ⟨hv,ht⟩ => ⟨ht,by rwa [Fo_nil h col inst hs hl] at hv⟩)
      (fun _ h => h) (fun _ _ h => h)).bind
    intro x hx
    apply (budget_read _).bind
    intro word _
    let cc : ColumnClaim := ⟨qkeccak,inst ++ x.1,word⟩
    apply (budget_require _ (fun check (both : last ∧ colTrue h col cc) =>
      And.intro (final_out P col hi committed hx.1 word x.2.2 both.2 (hx.2 ▸ check)) both.1)).bind
    intro _ _
    exact ((shape_only (opening c hc [cc])).carry (colTrue h col cc)).change
      (fun ⟨_, hcol⟩ => ⟨trueLast, hcol⟩) (fun _ _ => trivial)
      (fun r hr g => ⟨trivial, g.1 cc (hr ▸ List.mem_singleton_self _)⟩)
  · change Budget _ _ _ _ (0+(0+(0+20)))
    apply (((shape_only slot).carry last).change
      (fun g => (trueLast g.2).elim) (fun _ hs' => hs') (fun _ _ live => ⟨trivial, live⟩)).bind
    intro x _
    apply (budget_read last).bind
    intro word _
    apply (budget_require _ (fun _ (live : last) => live)).bind
    intro _ _
    exact (opening c hc [⟨qkeccak,inst ++ x.1,word⟩]).change id
      (fun _ _ => trivial) (fun _ _ holds => holds.2)

theorem closing_budget (P : Nat) (col : Nat → K) (opening : InputBudget P col)
    (inst output : List E) (hi : inst.length = P+4)
    (segment lanes : List E) (hs : segment.length = 1) (hl : lanes.length = 5)
    (committed : E) (c : KeccakClaim) (hc : ClaimShape P c) :
    Budget ((keccakOpen (P+4) (firstClaim inst segment lanes output committed) 1 1 committed).bind fun x =>
      VerifierProgram.readScalar.bind fun word =>
      (VerifierProgram.require (x.2.1.headD 0 * word = x.2.2)).bind fun _ =>
      inputTail (P+4) c [⟨qkeccak,inst ++ x.1,word⟩])
      (ClaimTrue (statesAt (P+4) col 12) P c ∧ OpenTrue (P+4) col inst segment lanes committed)
      (fun _ => True) (openings (P+4) col) (12+(0+(0+20))) := by
  exact larger_budget (by decide : 20 ≤ 12+(0+(0+20)))
    (exclusive_closing_budget P col opening inst output hi segment lanes hs hl committed c hc)

/-- Conditional budget of the pinned verifyKeccak, at the incoming instance
point from the table phase. The middle-state and output-lane checks are joint. -/
theorem verifier_budget_with_input (P : Nat) (col : Nat → K) (opening : InputBudget P col)
    (inst output : List E)
    (hi : inst.length = P+4) (ho : output.length = 25) :
    Budget (verifyKeccak (P+4) inst output)
      (outClaimsTrueMid (P+4) col inst output ∧ midAgree (P+4) col inst)
      (fun _ => True) (openings (P+4) col) (24*(P+4)+938) := by
  let h := P+4
  let δ := startDelta h col inst output
  rw [verifyKeccak_eq, gkrProg, keccakSegmentBits_eq,
    show 24*(P+4)+938 = 1+(5+(0+(12*(2*(P+4)+75)+(12+(0+(0+20)))))) by omega]
  apply ((coordinate_budget δ 6 1 [] (by decide)).change
    (claims_of_zeroOn h col inst output) (fun _ h => h)
    (fun seg _ (g : ZeroOn δ seg 6) => g)).bind
  intro segment hs
  apply (coordinate_budget δ 6 5 segment (by rw [hs])).bind
  intro lanes hl
  apply (budget_read (ZeroOn δ (segment ++ lanes) 6)).bind
  intro committed _
  let first := firstClaim inst segment lanes output committed
  let openMid := OpenTrue h col inst segment lanes committed
  have layers := (layers_budget P col 12 0 rfl first (firstClaim_shape committed hi hs)).carry openMid
  rw [← List.range_eq_range'] at layers
  apply (layers.change
    (fun g => zeroOn_of_first h P rfl col hi hs hl ho committed g.2 g.1)
    (fun _ h => h) (fun _ _ h => h)).bind
  intro c hc
  exact closing_budget P col opening inst output hi segment lanes hs hl committed c hc

theorem verifier_budget (P : Nat) (col : Nat → K) (inst output : List E)
    (hi : inst.length = P+4) (ho : output.length = 25) :
    Budget (verifyKeccak (P+4) inst output)
      (outClaimsTrueMid (P+4) col inst output ∧ midAgree (P+4) col inst)
      (fun _ => True) (openings (P+4) col) (24*(P+4)+938) :=
  verifier_budget_with_input P col (input_budget P col) inst output hi ho

/-- A wrong replayed Ethereum digest surviving the verifier with all returned
openings true for one fixed candidate column and claimed output table. The
instance point is sampled before running the original Annex C verifier. -/
theorem wrong_digest_bound (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (ok : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (S : Strategy) (history : List Ev) :
    expect S ((VerifierProgram.sampleChallenges (P+4)).bind (fun inst =>
      verifyKeccak (P+4) inst (reported (P+4) out inst))) history
      (fun r _ => indE (openings (P+4) col r)) ≤ (25*((P+4 : Nat) : ℝ≥0∞)+938) / 2^128 := by
  let h := P+4
  obtain ⟨δ, initial, catches⟩ := fixed_bad_lane h col out path ok wrong
  have main := (coordinate_budget δ h h [] (by simp)).bind (fun inst hi =>
    (verifier_budget P col inst (reported h out inst) hi (by simp [reported])).change
      (catches inst hi) (fun _ _ => trivial) (fun _ _ g => g))
  have bound := main.probability S history initial
  have total : h + (24*(P+4)+938) = 25*(P+4)+938 := by dsimp [h]; omega
  rw [total] at bound
  simpa only [errE, card_E, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
    div_eq_mul_inv] using bound

end AnnexC.VerifierBound
