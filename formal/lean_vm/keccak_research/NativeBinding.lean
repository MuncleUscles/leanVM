module

public import TraceBinding
public import ChallengeEncoding
public import LeanVM.Protocol.Keccak.Gkr
public import LeanVM.Protocol.Keccak.Candidate
public import LeanVM.Protocol.Keccak.Bits
public import LeanVM.Protocol.Keccak.LayerSum
public import LeanVM.Protocol.EndToEnd.Front.PubEscape
public import LeanVM.Parameters.Field
public import LeanVM.Protocol.Compile.SpecRules.Grind
public import LeanVM.Protocol.Compile.SpecRules.Bind
public import LeanVM.Protocol.EndToEnd.Front.FlockMech
public import Statement.Verifier.Keccak
public import LeanVM.Protocol.Field

/-! Binding of a padded byte path to the native Annex C first claim.
The column and reported output table are fixed before the independent uniform draws. -/

@[expose] public section
namespace AnnexC.Native

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front Finset
open scoped ENNReal

/-- The two lanes of the native verifier scalar, in wire order. -/
def nativeLanes (z : E) : Challenge.Native :=
  ((z.limb 0).lane.toFin, (z.limb 1).lane.toFin)

theorem sampler_lanes (s : KeccakState) :
    nativeLanes (Compile.challengeOf s) = ((Keccak.lane s 0).toFin, (Keccak.lane s 1).toFin) := rfl

/-- Instantiates the characteristic obstruction with the pinned verifier's actual scalar type. -/
theorem native_field_map_impossible : ¬ Nonempty (E →+* Challenge.Target) :=
  fun ⟨f⟩ => Challenge.no_binary_scalar_map E f

/-- The expected value of a payoff after appending independent uniform native field elements. -/
noncomputable def draw (payoff : List E → ℝ≥0∞) : Nat → List E → ℝ≥0∞
  | 0, acc => payoff acc
  | k + 1, acc => avgE fun c => draw payoff k (acc ++ [c])

private theorem draw_mono (f g : List E → ℝ≥0∞) (k : Nat) (acc : List E)
    (le : ∀ t, t.length = acc.length + k → f t ≤ g t) : draw f k acc ≤ draw g k acc := by
  induction k generalizing acc with
  | zero => exact le acc (by simp)
  | succ k ih =>
    apply avgE_mono
    intro c
    exact ih _ fun x hx => le x (by simp at hx; omega)

private theorem draw_bounded (f : List E → ℝ≥0∞) (k : Nat) (acc : List E) (b : ℝ≥0∞)
    (le : ∀ t, t.length = acc.length + k → f t ≤ b) : draw f k acc ≤ b := by
  induction k generalizing acc with
  | zero => exact le acc (by simp)
  | succ k ih =>
    apply avgE_le_of_le
    intro c
    exact ih _ fun x hx => le x (by simp at hx; omega)

private theorem avg_add_const (f : E → ℝ≥0∞) (b : ℝ≥0∞) :
    avgE (fun c => f c + b) ≤ avgE f + b := by
  have hc := avgE_le_of_le (f := fun _ => b) (c := b) fun _ => le_rfl
  calc
    _ = avgE f + avgE (fun _ => b) := by unfold avgE; rw [sum_add_distrib, mul_add]
    _ ≤ _ := add_le_add le_rfl hc

private theorem draw_add_const (f : List E → ℝ≥0∞) (b : ℝ≥0∞) (k : Nat) (acc : List E) :
    draw (fun r => f r + b) k acc ≤ draw f k acc + b := by
  induction k generalizing acc with
  | zero => exact le_rfl
  | succ k ih =>
    exact (avgE_mono fun c => ih (acc ++ [c])).trans (avg_add_const _ _)

/-- Iterating the pinned one-coordinate escape lemma gives the full native multilinear test. -/
theorem zero_test (δ : Nat → E) (h k : Nat) (acc : List E) (len : acc.length + k = h)
    (bad : ¬ ZeroOn δ acc h) :
    draw (fun t => indE (ZeroOn δ t h)) k acc ≤ errE k := by
  induction k generalizing acc with
  | zero => simp [draw, indE_of_not bad, errE]
  | succ k ih =>
    let Z := fun c : E => ZeroOn δ (acc ++ [c]) h
    have step : ∀ c, draw (fun t => indE (ZeroOn δ t h)) k (acc ++ [c]) ≤ indE (Z c) + errE k := by
      intro c
      by_cases good : Z c
      · rw [indE_of good]
        exact (draw_bounded _ _ _ 1 fun t _ => indE_le_one _).trans (le_self_add)
      · rw [indE_of_not good, zero_add]
        exact ih (acc ++ [c]) (by simp; omega) good
    calc
      _ ≤ avgE (fun c => indE (Z c) + errE k) := avgE_mono step
      _ ≤ avgE (fun c => indE (Z c)) + errE k := avg_add_const _ _
      _ ≤ errE 1 + errE k := add_le_add (zeroOn_escape δ (by omega) bad) le_rfl
      _ = errE (k + 1) := by unfold errE; push_cast; ring

/-- The 25 reported output-lane evaluations for a fixed claimed table. -/
noncomputable def reported (h : Nat) (out : Nat → KeccakState) (p : List E) : List E :=
  (List.range 25).map fun l => stepMle h p fun x => laneWord (out x) l

private theorem reported_get (h : Nat) (out : Nat → KeccakState) (p : List E) (l : Fin 25) :
    (reported h out p).getD l 0 = stepMle h p (fun x => laneWord (out x) l) := by
  simp [reported, List.getD_eq_getElem?_getD, l.isLt]

/-- Every path index is a row of this candidate's actual q_keccak column. -/
def row (h : Nat) (col : Nat → K) (out : Nat → KeccakState) (x : Fin (2^h)) : Trace.Row :=
  (inState h col 0 x, out x)

private theorem unequal_lane {a b : KeccakState} (ha : a ≠ b) :
    ∃ l : Fin 25, laneWord a l ≠ laneWord b l := by
  by_contra! h
  apply ha
  apply Vector.ext
  intro i hi
  have he := congrArg K.lane (h ⟨i,hi⟩)
  change Keccak.lane a i = Keccak.lane b i at he
  simpa only [lane_eq _ hi] using he

private theorem diff_bad {f g : Nat → K} {h : Nat} (x : Fin (2^h)) (ne : f x ≠ g x) :
    ¬ ZeroOn (fun i => ofK (f i) - ofK (g i)) [] h := by
  intro hz
  exact ne (ofK_injective (sub_eq_zero.mp ((zeroOn_nil _ _).mp hz x x.isLt)))

private theorem diff_zero {f g : Nat → K} {h : Nat} {pt : List E} (hp : pt.length = h)
    (he : stepMle h pt f = stepMle h pt g) :
    ZeroOn (fun i => ofK (f i) - ofK (g i)) pt h := by
  apply (zeroOn_full _ hp).mpr
  simpa only [mul_sub, sum_sub_distrib, stepMle] using sub_eq_zero.mpr he

def agrees (h : Nat) (col : Nat → K) (out : Nat → KeccakState) (p : List E) : Prop :=
  outClaimsTrueMid h col p (reported h out p) ∧ midAgree h col p

theorem fixed_bad_lane (h : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^h))) {message : List UInt8} {digest : Digest256}
    (ok : Trace.replay message (path.map (row h col out)) = some digest)
    (wrong : digest ≠ keccak256 message) :
    ∃ δ : Nat → E, ¬ ZeroOn δ [] h ∧ ∀ p : List E, p.length = h →
      agrees h col out p → ZeroOn δ p h := by
  obtain ⟨x, _, bad⟩ := Trace.wrong_digest_has_bad_segment (row h col out)
    (fun x => inState h col 1 x) path ok wrong
  change ¬ (inState h col 1 x = roundsFrom 0 12 (inState h col 0 x) ∧
    out x = roundsFrom 12 12 (inState h col 1 x)) at bad
  by_cases mid : inState h col 1 x = roundsFrom 0 12 (inState h col 0 x)
  · obtain ⟨l, hl⟩ := unequal_lane (Ne.symm (fun hy => bad ⟨mid,hy⟩))
    let f := fun i => laneWord (roundsFrom 12 12 (inState h col 1 i)) l
    let g := fun i => laneWord (out i) l
    refine ⟨fun i => ofK (f i) - ofK (g i), diff_bad x hl, ?_⟩
    intro pt hp agree
    apply diff_zero hp
    exact (agree.1 l l.isLt).trans (reported_get h out pt l)
  · obtain ⟨l, hl⟩ := unequal_lane (Ne.symm mid)
    let f := fun i => laneWord (roundsFrom 0 12 (inState h col 0 i)) l
    let g := fun i => col (i + 2^h * (25 + l))
    have value : laneWord (inState h col 1 x) l = g x := by
      rw [laneWord, lane_inState _ _ _ _ l.isLt]
      rfl
    refine ⟨fun i => ofK (f i) - ofK (g i), diff_bad x (value ▸ hl), ?_⟩
    intro pt hp agree
    exact diff_zero hp (agree.2 l l.isLt)

/-- The first claim uses one segment coordinate and five lane coordinates. Its
   opening must be true of this same candidate column. -/
def firstPass (P : Nat) (col : Nat → K) (out : Nat → KeccakState) (p q : List E) : Prop :=
  let y := reported (P+4) out p
  let seg := q.take 1
  let lanes := q.drop 1
  ∃ c : E, OpenTrue (P+4) col p seg lanes c ∧
    ClaimTrue (statesAt (P+4) col 0) P (firstClaim p seg lanes y c)

private theorem first_escape (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (p : List E) (hp : p.length = P+4) (bad : ¬ agrees (P+4) col out p) :
    draw (fun q => indE (firstPass P col out p q)) 6 [] ≤ errE 6 := by
  let h := P+4
  let y := reported h out p
  let δ := startDelta h col p y
  have hn : ¬ ZeroOn δ [] 6 := fun hzero => bad (claims_of_zeroOn h col p y hzero)
  refine (draw_mono _ (fun t => indE (ZeroOn δ t 6)) _ _ ?_).trans (zero_test δ 6 6 [] rfl hn)
  intro q hq
  change q.length = 6 at hq
  apply indE_mono
  rintro ⟨c, hOpen, hClaim⟩
  have hseg : (q.take 1).length = 1 := by simp [hq]
  have hlane : (q.drop 1).length = 5 := by simp [hq]
  have hz := zeroOn_of_first h P rfl col hp hseg hlane (show y.length = 25 by simp [y, reported]) c hOpen hClaim
  simpa only [List.take_append_drop] using hz

/-- For a fixed native candidate column and claimed output table, a wrong
   accepted padded digest survives truthful first-claim binding with probability
   at most (h+6)/2^128, h = P+4. The later layer checks and PCS are separate. -/
theorem wrong_digest_first_claim (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (ok : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) :
    draw (fun p => draw (fun q => indE (firstPass P col out p q)) 6 []) (P+4) [] ≤
      ((P+4+6 : Nat) : ℝ≥0∞) / 2^128 := by
  let h := P+4
  obtain ⟨δ, hn, catches⟩ := fixed_bad_lane h col out path ok wrong
  calc
    _ ≤ draw (fun p => indE (ZeroOn δ p h) + errE 6) h [] := by
      apply draw_mono
      intro p hp
      have hlen : p.length = h := by simpa [h] using hp
      by_cases hz : ZeroOn δ p h
      · rw [indE_of hz]
        exact (draw_bounded _ _ _ 1 fun q _ => indE_le_one _).trans le_self_add
      · rw [indE_of_not hz, zero_add]
        exact first_escape _ _ _ _ hlen (fun ha => hz (catches p hlen ha))
    _ ≤ draw (fun p => indE (ZeroOn δ p h)) h [] + errE 6 := draw_add_const _ _ _ _
    _ ≤ errE h + errE 6 := add_le_add (zero_test δ h h [] (by simp) hn) le_rfl
    _ = _ := by dsimp only [h]; unfold errE; rw [card_E]; push_cast; simp only [div_eq_mul_inv]; ring

open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- Bind a wrong padded digest to the actual packed twelve-layer verifier program.
The first uniform table point masks the fixed discrepancy with probability at most
h/2^128. At every other point the native round-by-round certificate carries the
discrepancy to the returned column and 64 slice claims with its stated budgets. -/
theorem wrong_digest_native_gkr (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (ok : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) :
    ∃ δ : Nat → E, ¬ ZeroOn δ [] (P+4) ∧
      draw (fun r => indE (ZeroOn δ r (P+4))) (P+4) [] ≤ ((P+4 : Nat) : ℝ≥0∞) / 2^128 ∧
      ∀ p : List E, p.length = P+4 →
        Nonempty (Spec (verifyKeccak (P+4) p (reported (P+4) out p))
          (fun _ => ¬ ZeroOn δ p (P+4))
          (fun res _ => ¬ ((∀ c ∈ res.1, colTrue (P+4) col c) ∧
            slicesTrue (P+4) col res.2.1 res.2.2))
          ((2 : ℝ≥0∞)⁻¹ ^ 125) (6 / 2^128) 0) := by
  let h := P+4
  obtain ⟨δ, hn, catches⟩ := fixed_bad_lane h col out path ok wrong
  refine ⟨δ, hn, ?_, ?_⟩
  · have ht := zero_test δ h h [] (by simp) hn
    simpa only [errE, card_E, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv] using ht
  · intro p hp
    let C : List Ev → Set Unit := fun _ => Set.univ
    have stable : Stable C := fun _ _ _ => rfl
    have card : ∀ hist, (C hist).ncard ≤ 1 := by simp [C]
    have h46 : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits-1) *
        ((1 : ℝ≥0∞) * errE 46) ≤ εmsg := by
      simpa only [show productBits - 1 = 46 by decide, one_mul, errE, div_eq_mul_inv] using
        grindingBits_discount 46
    have h3 : (1 : ℝ≥0∞) * errE 3 ≤ εmsg := by
      simpa only [show grindingBits 3 = 0 by decide, pow_zero, one_mul, errE, div_eq_mul_inv] using
        grindingBits_discount 3
    have cert := gkrSpec stable card (fun _ => True) (fun _ => col) P hp
      (show (reported h out p).length = 25 by simp [reported]) (T := 0) (εmax := εmsg) zero_le
      (by simpa only [Nat.cast_one] using h46) (by simpa only [Nat.cast_one] using h3)
    refine ⟨cert.mono ?_ ?_ le_rfl ?_ le_rfl⟩
    · intro _ hbad q _ holds
      exact hbad (catches p hp ⟨holds.1,holds.2.1⟩)
    · intro res hist doomed honest
      exact doomed () (Set.mem_univ ()) ⟨honest.1, honest.2, trivial⟩
    · simp only [errE, card_E, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_mul,
        div_eq_mul_inv, le_refl]

end AnnexC.Native
