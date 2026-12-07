import NativePackingWeight
import LeanVM.Facts.Layout
import LeanVM.Protocol.EndToEnd.Front.LayoutSizes
import LeanVM.Protocol.EndToEnd.Complete.Sizes

/-! Keccak's exact height window at the pinned verifier's size announcement.
The packing uses one 64-slot column and 28 separate columns per Keccak row.
The remaining space is shared with the bytecode, memory and five other tables. -/
namespace AnnexC.KeccakHeight

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakGkr
open AnnexC.Interactive AnnexC.VerifierBound
open scoped ENNReal

def otherWords (prog : LeanIsaProgram) (s : Sizes) : Nat :=
  3 * 2^s.logMem + 2^prog.logSize + 13 * 2^s.τ 0 + 13 * 2^s.τ 1 + 7 * 2^s.τ 2 +
    14 * 2^s.τ 3 + 14 * 2^s.τ 4

/-- Exact capacity test using the real stacked-column routing. -/
theorem fits (prog : LeanIsaProgram) (s : Sizes) (μ : Nat) :
    (verifierLayout prog s).stackLog ≤ μ ↔
      Whir.minLogStack ≤ μ ∧ otherWords prog s + 92 * 2^s.τ 5 ≤ 2^μ := by
  change (placementsOf (columnKappas s.logMem prog.logSize (tableLogs s))).2 ≤ μ ↔ _
  have logs : tableLogs s = [s.τ 0, s.τ 1, s.τ 2, s.τ 3, s.τ 4, s.τ 5] := rfl
  rw [logs, stackLog_columnKappas, max_le_iff, log2Ceil_eq_clog,
    Nat.clog_le_iff_le_pow (by decide)]
  unfold otherWords
  rw [pow_add]
  norm_num
  omega

theorem height_range (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog) :
    9 ≤ s.τ 5 ∧ s.τ 5 ≤ 23 := by
  have cap : (verifierLayout prog s).stackLog ≤ 30 := stackLog_verifierLayout prog s ▸ ha.2.2.2
  have room := ((fits prog s 30).mp cap).2
  refine ⟨s.minSteps_le, ?_⟩
  by_contra! h
  have big : 2^24 ≤ 2^s.τ 5 := Nat.pow_le_pow_right (by decide) h
  omega

/-- A one-instruction program suffices to attain each height at size-announcement time. -/
def oneInstruction : LeanIsaProgram := ⟨0, by decide, fun _ => .jump 0 0 0⟩

def onlyKeccak (h : Nat) : Sizes := ⟨1, by decide, fun j => if j = 5 then 2^h else 0⟩

theorem height_at (h : Nat) (lo : 9 ≤ h) :
    (onlyKeccak h).τ 5 = h := by
  change max (Nat.clog 2 (2^h)) 9 = h
  rw [Nat.clog_pow 2 h (by decide), max_eq_left lo]

theorem attainable (h : Nat) (lo : 9 ≤ h) (hi : h ≤ 23) :
    (onlyKeccak h).Admissible oneInstruction ∧ (onlyKeccak h).τ 5 = h := by
  have height := height_at h lo
  refine ⟨⟨by change 1 ≤ 1; decide, by change 1 ≤ 30; decide, ?_, ?_⟩, height⟩
  · intro j
    by_cases hj : j = 5
    · subst j
      change 2^h ≤ 2^30
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · simp [onlyKeccak, hj]
  · rw [← stackLog_verifierLayout]
    apply (fits oneInstruction (onlyKeccak h) _).mpr
    have overhead : otherWords oneInstruction (onlyKeccak h) = 68 := by
      unfold otherWords
      rfl
    have n : 2^h ≤ 2^23 := Nat.pow_le_pow_right (by decide) hi
    rw [overhead, height]
    change 16 ≤ 30 ∧ 68 + 92 * 2^h ≤ 2^30
    omega

/-- The actual eight-scalar header is accepted at every height in the window. -/
theorem accepted_header (h : Nat) (lo : 9 ≤ h) (hi : h ≤ 23)
    (rate : Nat) (hr : validRate rate) (cs : Whir.Complete.Commits) :
    Whir.Complete.Follows
      (fun cs' _ b => cs' = cs ∧ b = (verifierLayout oneInstruction (onlyKeccak h), rate))
      (LeanVM.Prover.Script.sendList (announce (onlyKeccak h) rate))
      (readAnnouncedSizes (bytecodeWords oneInstruction)) cs :=
  follows_readSizes oneInstruction (attainable h lo hi).1 hr cs

/-- The ceiling applies to accepted real headers and to the actual verifier
with twelve paired layers, all final openings, and every bad padded digest replay. -/
theorem after_header (prog : LeanIsaProgram) {l : List Ev} {a : Verifier.Layout × Nat}
    (header : (readAnnouncedSizes (bytecodeWords prog)).after l = some (.ret a))
    (col : Nat → K) (out : Nat → KeccakState) (S : Strategy) (history : List Ev) :
    ∃ s : Sizes, a.1 = verifierLayout prog s ∧ 9 ≤ s.τ 5 ∧ s.τ 5 ≤ 23 ∧
      expect S ((VerifierProgram.sampleChallenges (s.τ 5)).bind (fun pt =>
        verifyKeccak (s.τ 5) pt (Native.reported (s.τ 5) out pt))) history
        (fun r _ => indE (openings (s.τ 5) col r ∧ SignedRounds.badPath (s.τ 5) col out)) ≤
        1513 / 2^128 := by
  obtain ⟨s, ha, _, lay, _⟩ := readSizes_ret_sizes prog header
  obtain ⟨lo, hi⟩ := height_range prog s ha
  refine ⟨s, lay, lo, hi, ?_⟩
  have bound := NativePackingWeight.padded_path_bound (s.τ 5 - 4) col out S history
  rw [Nat.sub_add_cancel (by omega : 4 ≤ s.τ 5)] at bound
  simp only [NativePackingWeight.verifier_eq] at bound
  apply bound.trans
  apply ENNReal.div_le_div_right
  exact_mod_cast (show 25 * s.τ 5 + 938 ≤ 1513 by omega)

/-- The upper envelope at height 23 is between the 118-bit and 117-bit cutoffs.
This comparison is about the proven estimate. -/
theorem certified_bits : (2 : ℝ≥0∞)⁻¹^118 < 1513 / 2^128 ∧
    (1513 : ℝ≥0∞) / 2^128 ≤ (2 : ℝ≥0∞)⁻¹^117 := by
  constructor
  · apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
    norm_num

end AnnexC.KeccakHeight
