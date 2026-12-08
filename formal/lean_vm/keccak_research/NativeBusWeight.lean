import NativeBusCollision
import LeanVM.Protocol.EndToEnd.Complete.Theorem

namespace AnnexC.BusWalk
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.RingOpening AnnexC.CommitmentSelection
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

def bits (l : Layout) := busGrindingBits (busLayout [0,l.logMemory,l.logBytecode] l.push).depth

def busTail (l : Layout) (c : E) := ((verifyBusBalance computedBytecodeValue l).after
  [.grind (bits l),.sample c]).getD .fail

theorem bus_bounds (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog) :
    11 ≤ bits (verifierLayout prog s) ∧ bits (verifierLayout prog s) ≤ 64 := by
  refine ⟨bus_grind prog s,?_⟩
  unfold bits busGrindingBits
  rw [busLayout_depth_verifier]
  apply grindingBits_le_sixtyFour
  exact Nat.pow_le_pow_right (by decide) ((busDepth_le ha).trans (by decide))

theorem bus_cut (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog) :
    let l := verifierLayout prog s
    verifyBusBalance computedBytecodeValue l = .grind (bits l) (.sample (busTail l)) := by
  let l := verifierLayout prog s
  have depth : (busLayout [0,l.logMemory,l.logBytecode] l.push).depth < 64 := by
    rw [busLayout_depth_verifier]
    exact lt_of_le_of_lt (busDepth_le ha) (by decide)
  have nonzero : bits l ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) (bus_grind prog s))
  have raw : ∃ k : E → VerifierProgram BusResult,
      verifyBusBalance computedBytecodeValue l = .grind (bits l) (.sample k) := by
    rw [verifyBusBalance_eq]
    simp only [VerifierProgram.require,ite_eq_left depth,VerifierProgram.bind_eq,VerifierProgram.ret_bind]
    change ∃ _, ((VerifierProgram.grindProofOfWork (bits l)).bind _) = _
    simp only [VerifierProgram.grindProofOfWork,ite_eq_right nonzero,VerifierProgram.bind]
    exact ⟨_,rfl⟩
  obtain ⟨k,eq⟩ := raw
  change verifyBusBalance computedBytecodeValue l = .grind (bits l) (.sample (busTail l))
  have tail_eq : busTail l = k := by
    funext c
    simp [busTail,eq,VerifierProgram.after]
  rw [tail_eq,eq]

def atAnswer (h : List Ev) (z : List E) := (h ++ [.grind Whir.oodGrindingBits]) ++ z.map Ev.sample

noncomputable def afterBus (l : Layout) (rate : Nat) (d : Digest256) (S : Strategy)
    (h : List Ev) (z : List E) (f : StackObservation → List Ev → ℝ≥0∞) (c : E) : ℝ≥0∞ :=
  let t := atAnswer h z
  let y := S.msg t
  expect S (busTail l c) (((t ++ [.read y]) ++ [.grind (bits l)]) ++ [.sample c]) fun bus t' =>
    expect S (stages l rate (oodClaim z y) bus d) t' f

theorem avg_after_bus (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate : Nat) (d : Digest256) (S : Strategy) (h : List Ev) (z : List E)
    (f : StackObservation → List Ev → ℝ≥0∞) :
    let l := verifierLayout prog s
    avgE (afterBus l rate d S h z f) = afterPoint l rate computedBytecodeValue d S h z f := by
  dsimp only
  unfold afterPoint
  rw [bus_cut prog s ha]
  rfl

theorem after_bus_cap (l : Layout) (rate : Nat) (d : Digest256) (S : Strategy)
    (h : List Ev) (z : List E) (f : StackObservation → List Ev → ℝ≥0∞) (bound : ∀ r t, f r t ≤ 1) (c : E) :
    afterBus l rate d S h z f c ≤ 1 := by
  unfold afterBus
  exact cap _ _ _ _ 1 fun _ _ => cap _ _ _ _ 1 bound

/-- The nonce is supplied before this draw. Its check and the first bus
weight use the same output state, including in the case of a cache hit. -/
noncomputable def paid (log : Edges) (u : KeccakState) (y b : E) (width : Nat) (pay : E → ℝ≥0∞) :=
  mean ((perm (busInput u y b)).run log) (fun p =>
    Rom.ind (powOk width (Keccak.lane p.1 2) = true) * pay (challengeOf p.1))

noncomputable def risk (H : Nat) (log : Edges) (u : KeccakState) :=
  Rom.ind (sharedCap log u ∨ H < log.length)

theorem paid_bound (log : Edges) (u : KeccakState) (y b : E) (width H : Nat)
    (bits_ok : width ≤ 64) (room : H < population KeccakState)
    (pay : E → ℝ≥0∞) (bounded : ∀ v, pay v ≤ 1) :
    paid log u y b width pay ≤ correction KeccakState H * (2:ℝ≥0∞)⁻¹ ^ width * avgE pay +
      risk H log u := by
  by_cases bad : sharedCap log u ∨ H < log.length
  · rw [risk,Rom.ind_of bad]
    apply le_trans _ le_add_self
    exact mean_cap _ _ 1 fun p => (mul_le_mul' (Rom.ind_le_one _) (bounded _)).trans_eq (one_mul 1)
  · have size : log.length ≤ H := Nat.le_of_not_gt (fun hn => bad (.inr hn))
    have fresh : Common.forwardLookup log (busInput u y b) = none :=
      Classical.byContradiction fun no => bad (.inl (bus_cached log u y b no))
    rw [risk,Rom.ind_of_not bad,add_zero,paid,fresh_mean log _ fresh,mul_assoc]
    exact fresh_grind log _ fresh size room bits_ok pay

end AnnexC.BusWalk
