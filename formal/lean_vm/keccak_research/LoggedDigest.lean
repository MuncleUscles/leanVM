import MainDaExecution
import DerivedDigest
import LeanVM.Protocol.LeanVMSoundAS
import LeanVM.Protocol.EndToEnd.Execution
import LeanVM.Protocol.EndToEnd.Complete.KeccakPhase

namespace AnnexC.LoggedDigest

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom (cacheOf logExperiment)
open OracleComp OracleSpec
open scoped ENNReal

theorem region {prog : LeanIsaProgram} {input : PublicInput} {s : Sizes} {q : Column (leanIsaμ prog s)}
    (m : M3Holds (leanIsaInstance prog s) input q) :
    RegionValid (s.τ 5) (qkOf (verifierLayout prog s) (fromI prog s q)) := by
  intro i hi
  have v := m.2.2.2.2 (keccakRegion prog s) rfl ⟨i,hi⟩
  rw [← toI_fromI prog s q] at v
  have h0 := state_eq_inState prog s (fromI prog s q) 0 (by decide) ⟨i,hi⟩
  have h1 := state_eq_inState prog s (fromI prog s q) 1 (by decide) ⟨i,hi⟩
  exact h1.symm.trans ((v.trans (congrArg (keccakSegment 0) h0)))

/-- The same candidate of the first committed word supplies validated Keccak
rows and an execution represented by its witness. -/
def explains (prog : LeanIsaProgram) (input : PublicInput) (hist : List Ev) : Prop :=
  ∃ (s : Sizes) (rate : Nat) (w : Word), s.Admissible prog ∧
    Sound.announced prog hist = some (s,rate) ∧ firstWord hist = some w ∧
    ∃ q ∈ Candidates (leanIsaμ prog s) rate (Whir.Params.thr0Of (leanIsaμ prog s) rate) w,
      M3Holds (leanIsaInstance prog s) input q ∧ ¬DerivedDigest.wrongReplay prog s (fromI prog s q) ∧
      ∃ t, AssignmentRepresents (witnessOf prog s q) t ∧ ValidExecution prog input t ∧
        (prog = Guest.guestProgram → MainDaHash.BindsVisits t)

theorem from_good (prog : LeanIsaProgram) (input : PublicInput) (hist : List Ev)
    (ok : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).after hist = some (.ret true))
    (good : Sound.stmtG Whir.Params.openingIface prog input hist) : explains prog input hist := by
  obtain ⟨s,rate,w,hs,ann,root,q,hnear,hm⟩ := Sound.goodRun_cand _ _ _ ok good
  obtain ⟨t,rep,valid⟩ := execution_of_extracted hs hm
  refine ⟨s,rate,w,hs,ann,root,q,hnear,hm,fun bad => DerivedDigest.invalid_of_wrong_replay _ _ _ bad
    (region hm),t,rep,valid,?_⟩
  rintro rfl
  exact MainDaHash.valid_binds valid

noncomputable def history (z : Sound.Statement × Proof) (log : Log) : List Ev :=
  extractedHistory (lookH log) (lookF log) (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
    (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2

/-- Under leanVM's seeded random-oracle compilation, accepting without a
nearby committed stack whose entire 24-round padded replays and represented
execution satisfy the displayed predicate has an explicit query-dependent bound. -/
theorem logged_bound (A : Adversary) (Q : Nat) (budget : A.IsTotalQueryBound Q) :
    Pr{let z ← logExperiment A (verifierFam Sound.leanVmSeeds Sound.anyProgram)}[z.1.2 = true ∧
      ¬ explains z.1.1.1.1 z.1.1.1.2 (history z.1.1 z.2)] ≤
      ((Q+verifierQueries : Nat) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹^125 + ((5*(Q+verifierQueries) : Nat) : ℝ≥0∞)/2^256) := by
  have hb := romSound_logG Sound.anyProgram (Sound.anyCert Whir.Params.openingIface)
    Sound.leanVmSeeds (fun x => Sound.rootOk_stmtHistory x) εmsg
    (Sound.anyCert_bound Whir.Params.openingIface) A Q budget leanVmQueryBound
    Sound.isTotalQueryBound_leanVmFam (fun z log => ¬ explains z.1.1 z.1.2 (history z log))
    (fun z log _ ok bad => by
      simp only [Sound.leanVmSeeds, Sound.nodeAt_stmtHistory] at ok
      have ret := (Sound.after_extractedHistory (lookH log) (lookF log) ok).1
      have ng : ¬Sound.stmtG Whir.Params.openingIface z.1.1 z.1.2 (history z log) :=
        fun good => bad (from_good _ _ _ ret good)
      exact ⟨Sound.doomed_of_doomedRun Whir.Params.openingIface ok
        (Sound.doomedRun_of_verify Whir.Params.openingIface z.1.1 z.1.2 ok),
        Sound.not_anyG_of (c:=cacheOf log) Whir.Params.openingIface ok ng⟩)
  rw [leanVmQueryBound_eq,failBound] at hb
  exact hb

noncomputable def signedProgram (z : Sound.Statement) : VerifierProgram Bool := do
  Substitution.execution computedBytecodeValue (bytecodeWords z.1) (publicInputDigest z.2)
  return true

theorem signed_program_eq (z : Sound.Statement) : signedProgram z =
    leanVmVerifierProgram (bytecodeWords z.1) (publicInputDigest z.2) := by
  simp only [signedProgram,leanVmVerifierProgram,Substitution.execution_eq]

noncomputable def signedVerifier (z : Sound.Statement × Proof) : OracleComp KeccakCalls Bool :=
  verifierComp (Sound.leanVmSeeds.seed z.1) (signedProgram z.1) z.2

noncomputable def signedHistory (z : Sound.Statement × Proof) (log : Log) : List Ev :=
  extractedHistory (lookH log) (lookF log) (Sound.leanVmSeeds.seed z.1) (signedProgram z.1) z.2

/-- In the compiled signed-arithmetic program, the concrete budget covers all
the adversary's calls and the verifier's pinned allowance of 13,708 calls. -/
theorem signed_bound (A : Adversary) (Q : Nat) (budget : A.IsTotalQueryBound Q) :
    Pr{let z ← logExperiment A signedVerifier}[z.1.2 = true ∧
      ¬ explains z.1.1.1.1 z.1.1.1.2 (signedHistory z.1.1 z.2)] ≤
      ((Q+13708 : Nat) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹^125 + ((5*(Q+13708) : Nat) : ℝ≥0∞)/2^256) := by
  have f : signedVerifier = verifierFam Sound.leanVmSeeds Sound.anyProgram := by
    funext z
    rw [Sound.verifierFam_leanVm,signedVerifier,signed_program_eq]
    rfl
  have h : signedHistory = history := by
    funext z log
    simp only [signedHistory,history,signed_program_eq]
    rfl
  rw [f,h]
  exact logged_bound A Q budget

theorem query_cap {n : Nat} (hn : n ≤ 1048575) :
    (n : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹^125 + ((5*n : Nat) : ℝ≥0∞)/2^256) ≤ ((2 : ℝ≥0∞)⁻¹)^105 := by
  have hn' : (n : ℝ≥0∞) ≤ 1048575 := by exact_mod_cast hn
  have h5 : ((5*n : Nat) : ℝ≥0∞) ≤ 5242875 := by exact_mod_cast (show 5*n ≤ 5242875 by omega)
  calc
    _ ≤ (1048575 : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹^125 + 5242875/2^256) := by gcongr
    _ ≤ _ := by
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      norm_num

theorem signed_105 (A : Adversary) (Q : Nat) (budget : A.IsTotalQueryBound Q)
    (limit : Q ≤ 1034867) :
    Pr{let z ← logExperiment A signedVerifier}[z.1.2 = true ∧
      ¬ explains z.1.1.1.1 z.1.1.1.2 (signedHistory z.1.1 z.2)] ≤ ((2 : ℝ≥0∞)⁻¹)^105 :=
  (signed_bound A Q budget).trans (query_cap (by omega))

end AnnexC.LoggedDigest

