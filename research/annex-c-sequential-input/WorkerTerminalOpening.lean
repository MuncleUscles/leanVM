import WorkerInputBridge

namespace AnnexC.WorkerTerminalOpening
open Finset Wave3.PCS LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open AnnexC.LinkedClaims AnnexC.LinkedRound
open AnnexC.TwelveLayers (Strategy depth play)
open scoped Classical
local instance : Fact (Irreducible koalabearQuinticPoly) := ⟨quintic_irreducible⟩

structure InputStrategy where
  packets : List F → Claim → QuadraticOpening.Message
  slices : List F → Claim → AuthenticatedInput.Report

def price : ℚ := 20/2^128

/-- The suffix consists of P pack bits and one segment bit in the returned
claim. Rejecting a malformed claim is unreachable from a passing layer. -/
noncomputable def terminal (P : Nat) (col : Nat → K) (a : InputStrategy) (h : List F) (c : Claim) : ℚ :=
  if c.point.length=P+1 then
    let pk := c.point.take P
    let s := (c.point.drop P).headD 0
    BatchQuadratic.run (a.packets h c)
      (AuthenticatedInput.guard col pk s c.mu c.w (a.slices h c) h.length)
      (4+qkeccakSlotBits) h c.value
  else 0

theorem terminal_le (P : Nat) (col : Nat → K) (a : InputStrategy) (h : List F) (c : Claim) :
    terminal P col a h c ≤ (if TrueAt c P (statesAt (P+4) col 12) then 1 else 0)+price := by
  have pos : 0 ≤ price := by norm_num [price]
  unfold terminal
  split_ifs with shape truth truth
  · exact (BatchQuadratic.cap _ _ (fun _ _ => AuthenticatedInput.upper ..) ..).trans (by linarith)
  · rw [zero_add]
    let pk := c.point.take P
    let s := (c.point.drop P).headD 0
    have hp : pk.length=P := by simp [pk,shape]
    have tail : c.point.drop P=[s] := by
      have n : (c.point.drop P).length=1 := by simp [shape]
      obtain ⟨x,e⟩ := List.length_eq_one_iff.mp n
      simp [s,e]
    have split : pk++[s]=c.point := by rw [←tail]; exact List.take_append_drop ..
    exact InputPortBridge.native P col pk hp s c.mu c.w c.value h _ _ (by rwa [split])
  · linarith
  · linarith

noncomputable def game (P : Nat) (col : Nat → K) (a : Strategy) (input : InputStrategy) :
    Nat → List F → Claim → ℚ
  | 0, h, c => terminal P col input h c
  | n+1, h, c =>
    let step := depth n
    let m := a step h c
    if c.point.length = P+1 ∧ m.product.length = 47 ∧ first c P step m then
      chance c m (fun s hist p b t =>
        if p.length=P+1+11 then
          game P col a input n (h++hist++[b]) (returned P s p b t (m.aux hist p b t))
        else 0)
    else 0

theorem chance_shift (c : Claim) (m : Message c.point)
    (f g : F → List F → List F → F → F → ℚ) (B : ℚ) (pos : 0 ≤ B)
    (bound : ∀ s h p b t, f s h p b t ≤ g s h p b t + B) : chance c m f ≤ chance c m g+B := by
  have avg (u v : Challenge.Native → ℚ) (le : ∀ t, u t ≤ v t+B) : mean u ≤ mean v+B := by
    rw [←mean_add]; exact mean_mono _ _ le
  have inner (s : F) (ms : List (Option F)) (w : List Bool → F) (h p : List F) (v : F) :
      LayerContinuation.follow Challenge.encode ((ChiLayer.kappa F).eval s) (m.moves s) (m.reads s)
        (f s) ms w h p v ≤ LayerContinuation.follow Challenge.encode ((ChiLayer.kappa F).eval s)
        (m.moves s) (m.reads s) (g s) ms w h p v + B := by
    induction ms generalizing w h p v with
    | nil =>
      simp only [LayerContinuation.follow]
      split
      · exact avg _ _ (fun b => bound s h p (Challenge.encode b) _)
      · simpa using pos
    | cons mode rest ih =>
      simp only [LayerContinuation.follow]
      exact avg _ _ (fun _ => ih _ _ _ _)
  exact avg _ _ (fun u => inner (Challenge.encode u) _ _ _ _ _)

theorem game_le (P : Nat) (col : Nat → K) (a : Strategy) (input : InputStrategy) (n : Nat)
    (h : List F) (c : Claim) : game P col a input n h c ≤ play P col a n h c + price := by
  have pos : 0 ≤ price := by norm_num [price]
  induction n generalizing h c with
  | zero => exact terminal_le ..
  | succ n ih =>
    rw [game,play]
    split
    · apply chance_shift _ _ _ _ price pos
      intro s hist p b t
      split
      · exact ih ..
      · simpa using pos
    · simpa using pos

private theorem draw_shift (n : Nat) (f : List F → ℚ) (v : ℚ) :
    InitialSampling.draw n (fun p => f p + v) = InitialSampling.draw n f + v := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [InitialSampling.draw,ih,mean_add]

/-- Joint false-digest acceptance, conditional on bound graph openings and
authenticated midpoint word and input slices. The bound is for fresh uniform
interactive challenges in the proposed odd-field adaptation. -/
theorem bound (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) (msg : List UInt8) (digest : Digest256)
    (ok : Trace.replay msg (path.map (PaddedSegments.rows (P+4) col out)) = some digest)
    (wrong : digest ≠ KeccakHash.keccak256 msg)
    (a : List F → Strategy) (valid : ∀ t, TwelveLayers.Admissible P col (a t))
    (input : List F → InputStrategy) (send : List F → F)
    (slot : List F → QuadraticOpening.Message) (prior : List F → List F) (joint : List F → ℚ)
    (layers : ∀ t, let v := AdaptiveMiddle.parse P t
      joint t ≤ game P col (a t) (input t) 12 [] (AdaptiveMiddle.reported P col out v (send t)))
    (middle : ∀ t, let v := AdaptiveMiddle.parse P t
      joint t ≤ QuadraticOpening.run (slot t) qkeccakSlotBits (prior t)
        (MiddleOpening.slotWeight v.segment v.lane) (MiddleOpening.column P col v.pack v.channel) (send t)) :
    InitialSampling.draw (P+10) joint ≤ ((25*P+1026 : Nat) : ℚ)/2^128 := by
  have pos : 0 ≤ price := by norm_num [price]
  have h := AdaptiveMiddle.bound P col out path msg digest ok wrong a valid send slot prior
    (fun t => joint t+(-price))
    (fun t => by have h := (layers t).trans (game_le ..); linarith)
    (fun t => by have h := middle t; linarith)
  rw [draw_shift] at h
  unfold price at h
  push_cast at h ⊢
  linarith

end AnnexC.WorkerTerminalOpening
