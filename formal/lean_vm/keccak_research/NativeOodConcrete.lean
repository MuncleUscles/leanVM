import NativeOodBound
namespace AnnexC.OodEntry

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash
open AnnexC.FreshOod OracleComp OracleSpec MeasureTheory
open scoped ENNReal

open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd.Sound
open AnnexC.Interactive AnnexC.VerifierBound AnnexC.RingOpening AnnexC.RootSoundness

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192

theorem state_count : population KeccakState = 2^1600 := by
  change Fintype.card (Vector UInt64 25) = _
  exact Rom.card_vec 25 _

/-- At the pinned maximum of 30 OOD coordinates the correction and all repeat
terms fit underneath 2⁻¹²⁰, even with a 2¹²⁸ entry-log budget. -/
theorem numeric_120 (n : Nat) (height : n+1 ≤ 30) :
    correction KeccakState (2^128) ^ (n+1) * (7648888 / (2:ℝ≥0∞)^143) +
      (n:ℝ≥0∞) * repeatCharge (2^128) ≤ (2:ℝ≥0∞)⁻¹ ^ 120 := by
  let c : ℝ≥0∞ := 1025 / 1024
  have one : 1 ≤ c := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by dsimp [c]; finiteness)).mp
    norm_num [c,ENNReal.toReal_div]
  have small : correction KeccakState (2^128) ≤ c := by
    rw [correction,state_count]
    have pos : 0 < (2^1600 - 2^128 : Nat) := by decide
    have nonzero : (((2^1600 - 2^128 : Nat):ℝ≥0∞)) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) nonzero)
      (by dsimp [c]; finiteness)).mp
    simp only [c,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
    apply (div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num)).mpr
    exact_mod_cast (show 2^1600 * 1024 ≤ 1025 * (2^1600 - 2^128 : Nat) by decide)
  have powers := (pow_le_pow_left' small (n+1)).trans (pow_le_pow_right' one height)
  have size : (n:ℝ≥0∞) ≤ 30 := by exact_mod_cast (show n ≤ 30 by omega)
  unfold repeatCharge
  calc
    _ ≤ c^30 * (7648888/(2:ℝ≥0∞)^143) + 30 * (c *
        (((2^128 + 1 : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 576)) :=
      add_le_add (mul_le_mul_of_nonneg_right powers zero_le) (mul_le_mul' size (mul_le_mul_of_nonneg_right small zero_le))
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by dsimp [c]; finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by dsimp [c]; finiteness) (by dsimp [c]; finiteness)]
      norm_num [c,ENNReal.toReal_div,ENNReal.toReal_pow,
        ENNReal.toReal_mul,ENNReal.toReal_inv]

/-- Concrete 120-bit bound for the complete fixed-nonce hybrid experiment
through the real seeded prefix, starting with an empty permutation log.
The pinned layout bound discharges every numerical query-budget premise. -/
theorem seeded_120 (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (iv : Digest256) (a b : Four) (lo hi nonce : E) (rest : List E) (os : List (List Opening))
    (rootShape : Nat × Nat) (hashes : Bytes → Option Digest256) (S : Strategy)
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S
      (rootHistory a b lo hi rootShape hashes))
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some (verifierLayout prog s,rate))
    (valid : commitShapeOf (verifierLayout prog s).stackLog rate = some rootShape)
    (log : Edges) (empty : log = []) :
    let layout := verifierLayout prog s
    let d := publicInputDigest input
    let h := rootHistory a b lo hi rootShape hashes
    let C := Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) (wordOf (commits h) 0)
    let bad := fun (r : StackObservation) (_ : List Ev) => indE
      (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
    let verifierPrefix := (readAnnouncedSizes (bytecodeWords prog)).bind fun lr =>
      (commitStack lr.1.stackLog lr.2).bind fun _ => prefixProgram lr.1.stackLog
    mean ((do
      let seed ← perm (seedInput iv d)
      Compile.run perm verifierPrefix ⟨⟨seed,[],none⟩,a.words ++ b.words ++ lo :: hi :: nonce :: rest,os,[]⟩).run log)
      (fun p => p.1.elim 0 (fun z => afterPoint layout rate computedBytecodeValue d S h z.1 bad)) ≤
      (2:ℝ≥0∞)⁻¹ ^ 120 := by
  have cap : (verifierLayout prog s).stackLog ≤ 30 := stackLog_verifierLayout prog s ▸ ha.2.2.2
  have h : n+1 ≤ 30 := height ▸ cap
  have room : 2^128 < population KeccakState := by
    rw [state_count]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  have enough : log.length+3+n ≤ 2^128 := by rw [empty,List.length_nil]; omega
  have fresh (u : KeccakState) : Common.forwardLookup log (nonceInput u lo hi nonce) = none := by
    rw [empty]
    rfl
  exact (seeded_commitment prog s ha rate n adm height input iv a b lo hi nonce rest os
    rootShape hashes S words sizes valid log (2^128) enough room fresh).trans
    (numeric_120 n h)

end AnnexC.OodEntry
