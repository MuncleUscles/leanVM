import NativeQueryBudget
import NativeKeccakRowAssignment
import LeanVM.Protocol.LeanVMRpmAS
import LeanVM.Protocol.LeanVMRpmASC
import LeanVM.Protocol.Rpm.RpmRelabel
import LeanVM.Protocol.Rpm.RomRelabel
import LeanVM.Protocol.Extraction.Extract
import LeanVM.Protocol.Extraction.Sound
import Common.Linear

/-! Propagate the deployed Keccak query bound through the pinned agreement-set
and single-permutation experiments. This specializes the log and event argument
from AgreementPermutation.lean (oracle_bound, oracle_coins and permutation_bound).
The fresh-root cap and grinding terms retain their native values. The tightened
verifier-query premise enters both the two-oracle proof and the permutation
transfer. The result is a bound on acceptance without a matching assignment
of the real execution’s Keccak rows.

The game-cost proof follows leanVM@d3228718, Protocol/LeanVMRpm.lean:173–179.
Its original source is available under the project's MIT / Apache-2.0 licenses. -/
namespace AnnexC.NativeQuerySoundness

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom (cacheOf)
open LeanVM.Rpm AnnexC.AgreementStack OracleComp OracleSpec
open scoped ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Agreement-set failure including the final grind and the fresh Merkle-root term. -/
noncomputable def oracleError (Q : Nat) : ℝ≥0∞ :=
  ((Q + 13102 : Nat) : ℝ≥0∞) *
    ((2 : ℝ≥0∞)⁻¹^125 + ((5 * (Q + 13102) : Nat) : ℝ≥0∞)/2^256) +
    (2 : ℝ≥0∞)⁻¹^127 + (13102 : ℝ≥0∞)*(Sound.rootCap*(2^256 : ℝ≥0∞)⁻¹)

private theorem family (z : Sound.Statement × Proof) :
    IsTotalQueryBound (verifierFam Sound.leanVmSeeds Sound.anyProgram z) 13102 := by
  rw [Sound.verifierFam_leanVm]
  exact NativeQueryBudget.queryBound _ _ _

theorem selected_oracle (D : NearDecoder) {A : Adversary} {Q : Nat} (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← experiment A}[missing D z] ≤ oracleError Q := by
  -- Doom or failure, read off the final log.
  have h1 := romSound_logG Sound.anyProgram (Sound.anyCert Whir.Params.openingIface)
    Sound.leanVmSeeds (fun x ↦ Sound.rootOk_stmtHistory x) εmsg
    (Sound.anyCert_bound Whir.Params.openingIface) A Q hA 13102 family
    (fun z ℓ ↦ Fail Sound.leanVmSeeds ℓ ∨
      Rom.verify (lookH ℓ) (lookF ℓ)
        (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2 ≠ some true ∨
      ¬ Sound.stmtG Whir.Params.openingIface z.1.1 z.1.2 (extractedHistory (lookH ℓ) (lookF ℓ)
        (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2))
    (fun z ℓ hf hv hb ↦ by
      simp only [Sound.leanVmSeeds, Sound.nodeAt_stmtHistory] at hv
      rcases hb with hb | hb | hb
      · exact absurd hb hf
      · exact absurd hv hb
      · exact ⟨Sound.doomed_of_doomedRun Whir.Params.openingIface hv
          (Sound.doomedRun_of_verify Whir.Params.openingIface z.1.1 z.1.2 hv),
          Sound.not_anyG_of (c := cacheOf ℓ) Whir.Params.openingIface hv hb⟩)
  rw [Sound.logExperiment_eq_logged2, prEvent_map] at h1
  -- A fresh hit of the final proof of work, and a fresh root.
  have h2 := Sound.prEvent_logged2_hit_le A (Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram)
    13102 family (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  have h3 := Sound.prEvent_logged2_roots_le A (Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram)
    13102 family (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  rw [experiment_eq, expVerifier_eq, prEvent_map, oracleError]
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add (h1.trans (le_of_eq ?_)) h2))
      (h3.trans (le_of_eq ?_))))
  · rintro w ⟨hacc, hno⟩
    dsimp only at hacc hno ⊢
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨⟨hn1, hn2, hn2'⟩, hn3, hn3'⟩ := hne
    have hf : ¬ Fail Sound.leanVmSeeds w.2.2 := fun h ↦ hn1 ⟨hacc, Or.inl h⟩
    have hv : Rom.verify (lookH w.2.2) (lookF w.2.2)
        (leanVmSeed (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
        (leanVmVerifierProgram (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
        w.1.1.2 = some true := by
      by_contra h
      exact hn1 ⟨hacc, Or.inr (Or.inl h)⟩
    have hG : Sound.stmtG Whir.Params.openingIface w.1.1.1.1 w.1.1.1.2
        (extractedHistory (lookH w.2.2) (lookF w.2.2)
          (leanVmSeed (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
          (leanVmVerifierProgram (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
          w.1.1.2) := by
      by_contra h
      exact hn1 ⟨hacc, Or.inr (Or.inr h)⟩
    have hpre : w.1.2 <+: w.2.2 := not_not.mp hn2
    obtain ⟨seed, hseed, hav | ⟨j, hkj, hj, t, u, hej, hhit⟩⟩ := Sound.avail_or_hit hf hv w.1.2.length
    · obtain ⟨x, selected, good⟩ := select_good D hf hpre hv hG
        (fun seed' hseed' ↦ by
          rw [hseed] at hseed'
          cases hseed'
          exact hav) hn3' (Extraction.ExtractProofs.keysCover_supportKeys
            (Extraction.ExtractProofs.finite_of_keysCover (Sound.keysCover_lookH w.1.2)))
      exact hno ⟨x,selected,good⟩
    · exact hn2' ⟨j, hkj, hj, t, u, hej, hhit⟩
  · rw [failBound]
    rfl
  · rfl

private theorem selected_coins (D : NearDecoder)
    {B : OracleComp (unifSpec + KeccakCalls) (ProgramAndInput × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B hashCalls Q) :
    Pr{let z ← experimentCoins B}[missing D z] ≤ oracleError Q := by
  obtain ⟨A, hA, hle⟩ := exists_det (fun p ↦ do
      let (verdict, cache) ←
        (simulateQ KeccakCalls.randomOracle (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1 p.1.1.2 p.1.2)).run p.2
      return ((p.1, verdict), cache, p.2)) (missing D) B Q hB ∅
  exact hle.trans (selected_oracle D hA)

theorem weightedVerifier (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    Common.QueryCostAtMost (verifierWithHash callKeccak256 callKeccakF1600 prog input proof)
      hashBlocks (13102 * 2^30) := by
  have count := NativeQueryBudget.queryBound (bytecodeWords prog) (publicInputDigest input) proof
  rw [← verifier_eq] at count
  exact isWeightBound_of_isTotalQueryBound hashBlocks (2^30) count
    ((allQ_verifier prog input proof).mono fun _ h => hashBlocks_le_of_short h)

private theorem weightedGame {A : DetAdversary} {Q : ℕ} (hA : A.IsTotalQueryBound Q) :
    Common.QueryCostAtMost (game A) gameCost (Q + 13102 * 2^30) := by
  rw [game, Common.rpmGame2, simulateQ_pure, pure_bind]
  refine (isWeightBound_advEmbed (isWeightBound_advR_cost hA)).bind fun z ↦ ?_
  rw [postR, simulateQ_map]
  exact Common.isWeightBound_map _ (isWeightBound_hfEmbed_toRHF (weightedVerifier _ _ _))

private theorem selected_deterministic (D : NearDecoder) {A : DetAdversary} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detExperiment A}[missingPerm D z] ≤
      oracleError Q + rpmError (Q + 13102 * 2^30) := by
  rw [(detExperiment_evalDistEq A).prEvent_eq, game]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advR A) (fun _ z ↦ postR z)
    (fun _ z ↦ duplex_postR z) (Q + 13102 * 2^30) (weightedGame hA)
    (missingPerm D)
  refine h1.trans (add_le_add ((simulator_transfer D A).trans ?_) le_rfl)
  exact selected_coins D (isWeightBound_romAdv hA)

/-- The same, for an adversary with coins. -/
theorem selected_permutation (D : NearDecoder) {B : RandomPermutationAdversary} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← soundnessExperimentWithHash B}[missingPerm D z] ≤
      oracleError Q + rpmError (Q + 13102 * 2^30) := by
  obtain ⟨A, hA, hle⟩ := rpmExperiment_le_det hB (missingPerm D)
  exact hle.trans (selected_deterministic D hA)

theorem extraction (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[AgreementStack.absent z] ≤
      oracleError Q + rpmError (Q + 13102 * 2^30) := by
  have hb := selected_permutation newtonNearDecoder budget
  rw [← map_soundnessExperiment,prEvent_map] at hb
  rw [Substitution.experiment_eq]
  refine (prEvent_mono _ _ _ ?_).trans hb
  rintro z ⟨accepted,missing⟩
  refine ⟨accepted,?_⟩
  rintro ⟨x,selected,hx⟩
  obtain ⟨near,s,hs,eq,q,hq,hm,rows,t,run,rep,valid,da⟩ := hx
  exact missing ⟨x,selected,⟨near,s,hs,eq,q,hq,hm,rows,t,run,rep,valid,da⟩,
    t,run,AgreementStack.production selected run⟩

/-- The same improved bound on acceptance without an assignment of each executed
Keccak call to a distinct matching row in the selected commitment. -/
theorem assigned_rows (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[NativeKeccakRowAssignment.lacksAssignment z] ≤
      oracleError Q + rpmError (Q + 13102 * 2^30) :=
  (prEvent_mono _ _ _ (fun z hz => CommittedRows.absent_of_lacks
    (NativeKeccakRowAssignment.lacksRows_of z hz))).trans (extraction A Q budget)

end AnnexC.NativeQuerySoundness
