import NativeGkrSignedWhir
import LeanVM.Protocol.Compile.Rom.Extract

namespace AnnexC.GkrTransfer.Pow.RootWord
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Replay the pinned padded byte hash using only permutations already present
in the commitment-boundary log. An absent edge makes the result unavailable. -/
def hashAt (log : Edges) (bs : Bytes) : Option Digest256 :=
  keccak256With (m:=Option) (Common.forwardLookup log) bs

private theorem absorb_extends (log : Edges) (π : KeccakState → KeccakState)
    (agrees : ∀ x y, Common.forwardLookup log x = some y → π x = y) :
    ∀ n st data last, absorbWith (m:=Option) (Common.forwardLookup log) n st data = some last →
      absorbWith (m:=Id) π n st data = last := by
  intro n; induction n with
  | zero => intro st data last seen; exact agrees _ _ seen
  | succ n ih =>
    intro st data last seen
    cases first : absorbBlockWith (m:=Option) (Common.forwardLookup log) st (data.take rate) with
    | none => simp [absorbWith,first] at seen
    | some u =>
      have same : absorbBlockWith (m:=Id) π st (data.take rate) = u := agrees _ _ first
      simp only [absorbWith,first] at seen
      change absorbWith (m:=Id) π n (absorbBlockWith (m:=Id) π st (data.take rate)) (data.drop rate) = last
      rw [same]; exact ih _ _ _ seen

/-- Any completed cached hash has the same digest under every total extension
of those permutation answers, including the actual permutation in that run. -/
theorem hash_extends (log : Edges) (π : KeccakState → KeccakState)
    (agrees : ∀ x y, Common.forwardLookup log x = some y → π x = y) (bs : Bytes) (digest : Digest256)
    (seen : hashAt log bs = some digest) : keccak256With (m:=Id) π bs = digest := by
  cases h : absorbWith (m:=Option) (Common.forwardLookup log) (bs.length/rate) (Vector.replicate 25 0) bs with
  | none => simp [hashAt,keccak256With,h] at seen
  | some last =>
    have same := absorb_extends log π agrees _ _ _ _ h
    simp [hashAt,keccak256With,h] at seen
    unfold keccak256With
    rw [same]
    apply Vector.toArray_inj.mp
    exact seen

noncomputable def extracted (log : Edges) (root : E × E) (shape : Nat × Nat) : Word :=
  Compile.Rom.extract (hashAt log) (digestFromHalves root) shape.1 shape.2

private abbrev limit := 2^128
private theorem numeric : 127*(2:ℝ≥0∞)⁻¹^166 + (3*repeatCharge limit + (2:ℝ≥0∞)⁻¹^225) ≤ (2:ℝ≥0∞)⁻¹^159 := by
  have corr : correction KeccakState limit ≤ 2 := by
    rw [correction,state_count]
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [limit])) (by finiteness)).mp
    norm_num [limit,ENNReal.toReal_div,ENNReal.toReal_natCast]
  unfold repeatCharge
  apply le_trans (add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le) le_rfl))
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  unfold limit
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast]

/-- The prover may select both commitment halves after observing the entire
size-header history. The WHIR reference word is the pinned Merkle extractor
applied to exactly those halves, their checked shape and the observed cache. -/
theorem selected_root (P : Nat) (admitted : P+4 ≤ 23) (prog : LeanIsaProgram) (sz : Sizes)
    (ht : sz.τ 5 = P+4) (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate)
    (input : Digest256) (a b : Four) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words++b.words) = some (verifierLayout prog sz,rate))
    (valid : commitShapeOf (verifierLayout prog sz).stackLog rate = some shape)
    (hl : LayoutBounds (verifierLayout prog sz)) (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (root : KeccakState × Edges → E × E) (tape : KeccakState × Edges → List E)
    (paths : KeccakState × Edges → List (List Opening)) (S : Strategy) (h : List Ev) :
    let layout := verifierLayout prog sz
    let verdict := fun p : KeccakState × Edges =>
      let halves := root p
      let word := extracted p.2 halves shape
      let C := LeanVM.Protocol.EndToEnd.Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) word
      let st : VerifierProgramState := ⟨rootSponge p.1 halves.1 halves.2,tape p,paths p,[(digestFromHalves halves,shape)]⟩
      mean ((Compile.run perm (SignedWhir.afterRoot (layout,rate) input) st).run p.2) (RingBinding.ended fun cs =>
        ∃ q ∈ C, RingOpening.allHold q cs ∧ DerivedDigest.wrongReplay prog sz q)
    mean ((WordHistory.drawHeader prog input a b).run []) verdict ≤ (2:ℝ≥0∞)⁻¹^159 ∧
      ∀ (lo hi : E) (tail : List E) (os : List (List Opening)),
        verifyWith perm (bytecodeWords prog) input ⟨a.words++b.words++lo::hi::tail,os⟩ =
          (do let v ← WordHistory.drawHeader prog input a b
              let r ← Compile.run perm (SignedWhir.afterRoot (layout,rate) input)
                ⟨rootSponge v lo hi,tail,os,[(digestFromHalves (lo,hi),shape)]⟩
              match r with
              | none => pure false
              | some (_,last) => pure (last.stream.isEmpty && last.openings.isEmpty)) := by
  dsimp only
  simp only [SignedWhir.same_claims]
  constructor
  · apply le_trans (WordHistory.after_header_le prog input a b _ (127*(2:ℝ≥0∞)⁻¹^166) ?_ ?_) numeric
    · intro p; apply mean_cap
      rintro ⟨_|⟨cs,t⟩,log⟩
      · exact zero_le_one
      · exact indE_le_one _
    · intro p fresh len
      exact WhirClaims.root_bound prog sz P ht admitted rate adm (extracted p.2 (root p) shape) input hl hh low height _ p.2 rfl fresh len S h
  · intro lo hi tail os
    exact WhirClaims.native_at_header prog input a b lo hi tail os _ shape sizes valid

end AnnexC.GkrTransfer.Pow.RootWord
