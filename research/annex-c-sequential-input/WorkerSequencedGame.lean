import WorkerTerminalOpening

namespace AnnexC.WorkerSequencedGame
open Finset Wave3.PCS LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open AnnexC.LinkedClaims AnnexC.LinkedRound
open AnnexC.TwelveLayers (Strategy depth play)
open AnnexC.WorkerTerminalOpening (InputStrategy price terminal)
open AnnexC.QuadraticOpening (dot step packet)
open scoped Classical
local instance : Fact (Irreducible koalabearQuinticPoly) := ⟨quintic_irreducible⟩

abbrev Leaf := List F → Claim → ℚ

/-- The order on the pinned verifier tape is twelve paired layers, the middle
word opening, and the input slice opening (Verifier/Keccak.lean:199-214). -/
noncomputable def layers (P : Nat) (a : Strategy) (endGame : Leaf) : Nat → List F → Claim → ℚ
  | 0, h, c => endGame h c
  | n+1, h, c =>
    let step := depth n
    let m := a step h c
    if c.point.length = P+1 ∧ m.product.length=47 ∧ first c P step m then
      chance c m (fun s hist p b t =>
        if p.length=P+1+11 then layers P a endGame n (h++hist++[b]) (returned P s p b t (m.aux hist p b t))
        else 0)
    else 0

noncomputable def ideal (P : Nat) (col : Nat → K) : Leaf := fun _ c =>
  if TrueAt c P (statesAt (P+4) col 12) then 1 else 0

private theorem layers_ideal (P : Nat) (col : Nat → K) (a : Strategy) (n : Nat) (h : List F) (c : Claim) :
    layers P a (ideal P col) n h c = play P col a n h c := by
  induction n generalizing h c with
  | zero => rfl
  | succ n ih => simp only [layers,play,ih]

theorem layers_shift (P : Nat) (a : Strategy) (f g : Leaf) (B : ℚ) (pos : 0 ≤ B)
    (bound : ∀ h c, f h c ≤ g h c+B) (n : Nat) (h : List F) (c : Claim) :
    layers P a f n h c ≤ layers P a g n h c+B := by
  induction n generalizing h c with
  | zero => exact bound ..
  | succ n ih =>
    simp only [layers]
    split
    · apply WorkerTerminalOpening.chance_shift _ _ _ _ B pos
      intro s hist p b t
      split
      · exact ih ..
      · simpa using pos
    · simpa using pos

private theorem layers_zero (P : Nat) (a : Strategy) (n : Nat) (h : List F) (c : Claim) :
    layers P a (fun _ _ => 0) n h c = 0 := by
  have zero (c : Claim) (m : Message c.point) : chance c m (fun _ _ _ _ _ => 0)=0 := by
    have inner (s : F) (ms : List (Option F)) (w : List Bool → F) (h p : List F) (v : F) :
        LayerContinuation.follow Challenge.encode ((ChiLayer.kappa F).eval s) (m.moves s) (m.reads s)
          (fun _ _ _ _ => 0) ms w h p v = 0 := by
      induction ms generalizing w h p v with
      | nil => simp [LayerContinuation.follow]
      | cons mode rest ih => simp [LayerContinuation.follow,ih]
    simp [chance,inner,mean]
  induction n generalizing h c with
  | zero => rfl
  | succ n ih => simp [layers,ih,zero]

private theorem layers_cap (P : Nat) (a : Strategy) (f : Leaf) (B : ℚ) (pos : 0 ≤ B)
    (bound : ∀ h c, f h c ≤ B) (n : Nat) (h : List F) (c : Claim) :
    layers P a f n h c ≤ B := by
  simpa only [layers_zero,zero_add] using layers_shift P a f (fun _ _ => 0) B pos
    (fun h c => by simpa using bound h c) n h c

/-- Both the reported word and the continuation may depend on all samples
and on the preceding layer transcript. The word is authenticated before
the verifier continues to the 64 input slices. -/
noncomputable def word (msg : QuadraticOpening.Message) (report : List F → F → F)
    (next : List F → ℚ) : Nat → List F → (Nat → F) → (Nat → F) → F → ℚ
  | 0,h,f,g,v => if report h v=g 0 ∧ f 0*report h v=v then next h else 0
  | n+1,h,f,g,v => mean fun u => let r := Challenge.encode u
    word msg report next n (h++[r]) (step r f) (step r g) ((packet v (msg h v)).eval r)

private theorem word_cap (msg : QuadraticOpening.Message) (report : List F → F → F) (next : List F → ℚ)
    (B : ℚ) (pos : 0 ≤ B) (cap : ∀ h, next h ≤ B) (n : Nat) (h : List F) (f g : Nat → F) (v : F) :
    word msg report next n h f g v ≤ B := by
  induction n generalizing h f g v with
  | zero => rw [word]; split; exact cap _; exact pos
  | succ n ih => exact (mean_mono _ _ (fun _ => ih ..)).trans (mean_const B).le

private theorem word_le (msg : QuadraticOpening.Message) (report : List F → F → F) (next : List F → ℚ)
    (cap : ∀ h, next h ≤ 1) (n : Nat) (h : List F) (f g : Nat → F) (v : F) :
    word msg report next n h f g v ≤ QuadraticOpening.run msg n h f g v := by
  induction n generalizing h f g v with
  | zero =>
    rw [word,QuadraticOpening.run]
    split_ifs with both eq eq
    · exact cap _
    · exact False.elim (eq (both.2.symm.trans (by rw [both.1])))
    · norm_num
    · rfl
  | succ n ih => exact mean_mono _ _ (fun _ => ih ..)

structure StrategyAfterLayers where
  middle : List F → Claim → QuadraticOpening.Message
  claimedWord : List F → Claim → List F → F → F
  input : InputStrategy

noncomputable def tailGame (P : Nat) (col : Nat → K) (address : AdaptiveMiddle.Address) (sent : F)
    (a : StrategyAfterLayers) : Leaf := fun h c =>
  word (a.middle h c) (a.claimedWord h c) (fun full => terminal P col a.input full c) qkeccakSlotBits h
    (MiddleOpening.slotWeight address.segment address.lane) (MiddleOpening.column P col address.pack address.channel) sent

private theorem terminal_cap (P : Nat) (col : Nat → K) (a : InputStrategy) (h : List F) (c : Claim) :
    terminal P col a h c ≤ 1 := by
  unfold terminal
  split
  · exact BatchQuadratic.cap _ _ (fun _ _ => AuthenticatedInput.upper ..) ..
  · norm_num

private theorem tail_cap (P : Nat) (col : Nat → K) (v : AdaptiveMiddle.Address) (sent : F)
    (a : StrategyAfterLayers) (h : List F) (c : Claim) :
    tailGame P col v sent a h c ≤ 1 := word_cap _ _ _ 1 (by norm_num) (fun _ => terminal_cap ..) ..

private theorem tail_le (P : Nat) (col : Nat → K) (v : AdaptiveMiddle.Address) (sent : F)
    (a : StrategyAfterLayers) (h : List F) (c : Claim) :
    tailGame P col v sent a h c ≤ ideal P col h c+price := by
  have pos : 0 ≤ ideal P col h c+price := by unfold ideal price; split <;> norm_num
  apply word_cap _ _ _ _ pos
  exact fun full => WorkerTerminalOpening.terminal_le P col a.input full c

private theorem tail_bad (P : Nat) (col : Nat → K) (v : AdaptiveMiddle.Address) (sent : F)
    (a : StrategyAfterLayers) (h : List F) (c : Claim)
    (bad : sent ≠ (1-v.segment)*InitialAuthentication.opened (inState (P+4) col 1) v.pack v.channel v.lane) :
    tailGame P col v sent a h c ≤ 12/(2^128 : ℚ) :=
  (word_le _ _ _ (fun _ => terminal_cap ..) ..).trans
    (MiddleOpening.authenticated P col v.pack v.channel v.lane v.segment sent h _ bad)

noncomputable def game (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (a : List F → Strategy) (suffix : List F → StrategyAfterLayers) (send : List F → F)
    (t : List F) : ℚ :=
  let v := AdaptiveMiddle.parse P t
  layers P (a t) (tailGame P col v (send t) (suffix t)) 12 [] (AdaptiveMiddle.reported P col out v (send t))

open AnnexC.PaddedSegments (rows advertised expected)
open AnnexC.PaddedClaim (first corner corner_size)
open AnnexC.InitialAuthentication (opened)
open AnnexC.NativeChallengeWeights (ev)

/-- Padded-digest soundness for one sequential interactive game. The two
terminal tests consume fresh randomness in verifier order. Both reports may
depend on every previous challenge. The committed column and the enforced
carry relations are fixed throughout. -/
theorem bound (P : Nat) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) (msg : List UInt8) (digest : Digest256)
    (ok : Trace.replay msg (path.map (rows (P+4) col out)) = some digest)
    (wrong : digest ≠ KeccakHash.keccak256 msg)
    (a : List F → Strategy) (valid : ∀ t, TwelveLayers.Admissible P col (a t))
    (suffix : List F → StrategyAfterLayers) (send : List F → F) :
    InitialSampling.draw (P+10) (game P col out a suffix send) ≤ ((25*P+1026 : Nat) : ℚ)/2^128 := by
  obtain ⟨i,m,l,_,ne⟩ := PaddedRun.bad_corner P col out path msg digest ok wrong
  let c := corner 4 (i.val%16)
  let z := corner (P+1) (i.val/16+2^P*m.val)
  let y := corner 5 l.val
  let b := c++(z++y)
  have shape : b.length=P+10 := by simp [b,c,z,y,corner_size]; omega
  let f := InitialTable.flat P (advertised (P+4) col out)
  let g := InitialTable.flat P (expected (P+4) col)
  have differs : ev b f ≠ ev b g := by
    rw [InitialTable.full P _ c z y (corner_size ..) (corner_size ..) (corner_size ..),
      InitialTable.full P _ c z y (corner_size ..) (corner_size ..) (corner_size ..)]
    exact fun eq => ne ((PaddedClaim.true_iff ..).mpr eq)
  let B : ℚ := ((24*P+1016 : Nat) : ℚ)/2^128
  have cap (t : List F) : game P col out a suffix send t ≤ 1 :=
    layers_cap _ _ _ 1 (by norm_num) (fun _ _ => tail_cap ..) ..
  have off (t : List F) (len : t.length=b.length) (diff : ev t f ≠ ev t g) : game P col out a suffix send t ≤ B := by
    let v := AdaptiveMiddle.parse P t
    obtain ⟨hc,hp,hl,split⟩ := AdaptiveMiddle.cut P t (len.trans shape)
    change AdaptiveMiddle.tape v = t at split
    change v.pack.length=P at hp
    change v.channel.length=4 at hc
    change v.lane.length=5 at hl
    by_cases eq : send t = (1-v.segment)*opened (inState (P+4) col 1) v.pack v.channel v.lane
    · have valueEq := (InitialAuthentication.committed_iff P col out v.pack v.channel v.lane v.segment (send t) hp).mpr eq
      have claimEq : AdaptiveMiddle.reported P col out v (send t) = first P col out (v.pack++[v.segment]) v.channel v.lane := by
        unfold AdaptiveMiddle.reported; rw [valueEq]
      let c0 := AdaptiveMiddle.reported P col out v (send t)
      have cmp := layers_shift P (a t) (tailGame P col v (send t) (suffix t)) (ideal P col)
        price (by norm_num [price]) (fun _ _ => tail_le ..) 12 [] c0
      rw [layers_ideal] at cmp
      have reject : ¬TrueAt c0 P (statesAt (P+4) col 0) := by
        dsimp only [c0]
        rw [claimEq]
        intro yes
        apply diff
        rw [←split]
        have hz : (v.pack++[v.segment]).length=P+1 := by simp [hp]
        exact (InitialTable.full P _ v.channel _ v.lane hc hz hl).trans
          (((PaddedClaim.true_iff ..).mp yes).trans (InitialTable.full P _ v.channel _ v.lane hc hz hl).symm)
      have rate := TwelveLayers.twelve P col (a t) (valid t) c0 reject
      exact cmp.trans ((add_le_add rate (le_refl price)).trans (le_of_eq (by dsimp [B,price]; push_cast; ring)))
    · apply (layers_cap P (a t) _ (12/(2^128 : ℚ)) (by norm_num) (fun h c => tail_bad _ _ v _ (suffix t) h c eq) 12 [] _).trans
      dsimp [B]; push_cast; apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have result := InitialSampling.budget b f g differs (game P col out a suffix send) B
    (by dsimp [B]; positivity) (fun t _ => cap t) off
  rw [shape] at result
  refine result.trans (le_of_eq ?_); dsimp [B]; push_cast; ring

end AnnexC.WorkerSequencedGame
