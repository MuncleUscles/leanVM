import AgreementStack
import LeanVM.Protocol.LeanVMRpmAS
import LeanVM.Protocol.LeanVMRpmASC
import LeanVM.Protocol.Rpm.RpmRelabel
import LeanVM.Protocol.Rpm.RomRelabel
import LeanVM.Protocol.Extraction.Extract
import LeanVM.Protocol.Extraction.Sound
import Common.Linear

/-! The agreement-set argument of leanVM@d3228718, LeanVMSoundAS.lean:64–141
and LeanVMRpmAS.lean:95–205, applied to the selected stack and its own
execution. The good-run, final-grind, Merkle-root and indifferentiability
estimates are the upstream estimates. -/
namespace AnnexC.AgreementStack

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom (cacheOf)
open OracleComp OracleSpec
open scoped ENNReal

def missing (D : NearDecoder) (z : Outcome) : Prop :=
  let H := fun x => z.adversaryCache (.inl x)
  z.accepted ∧ ¬ ∃ x, select D z.program z.input H (Extraction.supportKeys H)
    (fun s => z.adversaryCache (.inr s)) z.proof = some x ∧ Explains z.program z.input x

/-- Only the adversary's own oracle answers enter the selected stack. -/
theorem oracle_bound (D : NearDecoder) {A : Adversary} {Q : Nat} (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← experiment A}[missing D z] ≤ soundnessErrorAS Q := by
  -- Doom or failure, read off the final log.
  have h1 := romSound_logG Sound.anyProgram (Sound.anyCert Whir.Params.openingIface)
    Sound.leanVmSeeds (fun x ↦ Sound.rootOk_stmtHistory x) εmsg
    (Sound.anyCert_bound Whir.Params.openingIface) A Q hA leanVmQueryBound
    Sound.isTotalQueryBound_leanVmFam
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
    leanVmQueryBound Sound.isTotalQueryBound_leanVmFam (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  have h3 := Sound.prEvent_logged2_roots_le A (Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram)
    leanVmQueryBound Sound.isTotalQueryBound_leanVmFam (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  rw [experiment_eq, expVerifier_eq, prEvent_map, soundnessErrorAS]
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
  · rw [leanVmQueryBound_eq, failBound]
    rfl
  · rw [leanVmQueryBound_eq]
    rfl


theorem keys_congr (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    {H : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hc : Extraction.MerkleProofs.KeysCover H keys) (hc' : Extraction.MerkleProofs.KeysCover H keys')
    (F : KeccakState → Option KeccakState) (π : Proof) :
    select D prog input H keys F π = select D prog input H keys' F π := by
  simp only [select,Extraction.committedWordC,Extraction.ExtractProofs.committedLeaves_keys_congr hc hc']

theorem extend (D : NearDecoder) {prog : LeanIsaProgram} {input : PublicInput}
    {H : Bytes → Option Digest256} {keys : List Bytes} {F F' : KeccakState → Option KeccakState}
    {π : Proof} {x : Selection} (hx : select D prog input H keys F π = some x)
    (ext : ∀ s v, F s = some v → F' s = some v) : select D prog input H keys F' π = some x := by
  unfold select at hx ⊢
  simp only [Bind.bind] at hx ⊢
  obtain ⟨seed,hs,hx⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp hx
  have hs' : (leanVmSeed (bytecodeWords prog) (publicInputDigest input)).run H F' = some seed := by
    rw [Sound.leanVmSeed_run_option] at hs ⊢
    obtain ⟨d,hd,ht⟩ := Option.bind_eq_some_iff.mp hs
    rw [hd,Option.bind_some]
    exact ext _ _ ht
  rw [hs',Option.bind_some,replayU_mono hr ext,Option.bind_some]
  exact hx

noncomputable def transcriptSelection (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (T : PermutationTranscript) (π : Proof) : Option Selection :=
  let paths := keccakEvaluationsOfTranscript T
  select D prog input (lookupEvaluation paths) (paths.map (·.1)) (Rpm.firstForward T) π

def missingPerm (D : NearDecoder) (z : ExperimentOutcomeWithHash) : Prop :=
  z.accepted ∧ ¬ ∃ x, transcriptSelection D z.program z.input z.transcript z.proof = some x ∧
    Explains z.program z.input x

open LeanVM.Rpm

theorem oracle_coins (D : NearDecoder)
    {B : OracleComp (unifSpec + KeccakCalls) (ProgramAndInput × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B hashCalls Q) :
    Pr{let z ← experimentCoins B}[missing D z] ≤ soundnessErrorAS Q := by
  obtain ⟨A, hA, hle⟩ := exists_det (fun p ↦ do
      let (verdict, cache) ←
        (simulateQ KeccakCalls.randomOracle (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1 p.1.1.2 p.1.2)).run p.2
      return ((p.1, verdict), cache, p.2)) (missing D) B Q hB ∅
  exact hle.trans (oracle_bound D hA)

/-- **The random-oracle game of the transfer is bounded by the random-oracle experiment** of the
transfer's adversary, for the agreement-set extractor: the transcript's evaluations are the
cache's hash answers, and its first forward answers extend the cache's `F` answers, so wherever
the random-oracle extractor returns a valid execution, the transcript's returns it. -/
theorem simulator_transfer (D : NearDecoder) (A : DetAdversary) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR A) x) >>= fun a ↦
          (fun _ z ↦ postR z) x a)}[missingPerm D a] ≤
      Pr{let z ← experimentCoins (romAdv A)}[missing D z] := by
  set X := Common.advS2 Common.keccakPadding Common.KState.zero (advR A)
  set J := (simulateQ HFS.romImpl X).run ∅ with hJ
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR A) x) >>= fun a ↦
        (fun _ z ↦ postR z) x a) =
      J >>= fun p ↦ (simulateQ HFS.romImpl (postR p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, hJ, X]
  rw [e1]
  have e2 : experimentCoins (romAdv A) =ᵈ J >>= fun p ↦ verifierPhase p.1.1 (cmap p.2) := by
    rw [experimentCoins_eq, romAdv, simulateQ_map, StateT.run_map]
    have h := run_ofRHF X ∅
    rw [cmap_empty] at h
    rw [bind_map_left]
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  rw [e2.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  have ht := transcriptHashes_eq_of_mem_support A hp
  have hf := cacheF_firstForward A hp
  rw [postR, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map,
    verifierPhase, prEvent_map]
  have h := (run'_toRHF (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1.1 p.1.1.1.2
    p.1.1.2) p.2).prEvent_eq (fun v ↦ missingPerm D ((p.1.1, v), p.1.2))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  refine h.le.trans (prEvent_mono _ _ _ fun r hr ↦ ?_)
  refine ⟨hr.1, fun ⟨t, hte, htv⟩ ↦ hr.2 ⟨t, ?_, htv⟩⟩
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
      fun x ↦ cmap p.2 (.inl x) := by
    rw [ht]
    funext m
    rw [cmap_inl]
  unfold transcriptSelection
  have hc : Extraction.MerkleProofs.KeysCover (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2))
      ((keccakEvaluationsOfTranscript p.1.2).map (·.1)) :=
    Extraction.ExtractProofs.keysCover_hashesOf _
  rw [keys_congr D _ _ hc
    (Extraction.ExtractProofs.keysCover_supportKeys (Extraction.ExtractProofs.finite_of_keysCover hc)),
    hH]
  exact extend D hte fun s y hs ↦ hf s y hs

/-- **Knowledge soundness in the random-permutation model, for the agreement-set extractor**, for
a deterministic adversary of at most `Q` queries to `π` and `π⁻¹`. -/
theorem permutation_bound (D : NearDecoder) {A : DetAdversary} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detExperiment A}[missingPerm D z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  rw [(detExperiment_evalDistEq A).prEvent_eq, game]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advR A) (fun _ z ↦ postR z)
    (fun _ z ↦ duplex_postR z) (Q + verifierPermCalls) (isWeightBound_game hA)
    (missingPerm D)
  refine h1.trans (add_le_add ((simulator_transfer D A).trans ?_) le_rfl)
  exact oracle_coins D (isWeightBound_romAdv hA)

/-- The same, for an adversary with coins. -/
theorem permutation_bound_coins (D : NearDecoder) {B : RandomPermutationAdversary} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← soundnessExperimentWithHash B}[missingPerm D z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  obtain ⟨A, hA, hle⟩ := rpmExperiment_le_det hB (missingPerm D)
  exact hle.trans (permutation_bound D hA)

/-- The production Newton/lite extractor returns the selected candidate's
execution whenever the corresponding agreement-set extraction succeeds. -/
theorem production {prog : LeanIsaProgram} {input : PublicInput} {T : Common.OracleQueryLog}
    {π : Proof} {x : Selection} {t : Execution prog}
    (sel : transcriptSelection newtonNearDecoder prog input (permutationQueries T) π = some x)
    (run : execution prog input x = some t) : transcriptExtractor prog input T π = some t := by
  have h : transcriptExtractorAS newtonNearDecoder prog input T π = some t := by
    unfold transcriptExtractorAS transcriptExtractorASWithHash
    rw [← project]
    unfold transcriptSelection at sel
    rw [sel,Option.bind_some,run]
  have h1 : transcriptExtractorASC newtonValsDecoder prog input T π = some t := by
    rw [transcriptExtractorASC_eq]
    exact h
  have h2 := Sound.extractASF_of_extractASC newtonValsDecoder h1
  have h3 := Extraction.AS.extractM_of_ASF newtonValsDecoder (T := T) h2
  show Extraction.AS.extractL prog input (permutationQueries T) π = some t
  rw [Extraction.AS.extractL_eq,Extraction.AS.extractP_eq,Extraction.AS.extractC_eq,Extraction.AS.extractA_eq]
  exact h3

/-- In the actual single-permutation experiment the retained stack and the
production extractor name the same execution. Only adversary queries, including
forward and inverse calls, supply the transcript used by extraction. -/
def absent (z : ExperimentOutcome) : Prop :=
  z.accepted ∧ ¬ ∃ x, transcriptSelection newtonNearDecoder z.program z.input
    (permutationQueries z.transcript) z.proof = some x ∧ Explains z.program z.input x ∧
    ∃ t, execution z.program z.input x = some t ∧
      transcriptExtractor z.program z.input z.transcript z.proof = some t

theorem signed_bound (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[absent z] ≤ knowledgeSoundnessBound Q := by
  rcases le_or_gt Q (2^128) with cap | cap
  · have hb := (permutation_bound_coins newtonNearDecoder budget).trans (soundnessRpmAS_le_statement cap)
    rw [← map_soundnessExperiment,prEvent_map] at hb
    rw [Substitution.experiment_eq]
    refine (prEvent_mono _ _ _ ?_).trans hb
    rintro z ⟨accepted,missing⟩
    refine ⟨accepted,?_⟩
    rintro ⟨x,selected,hx⟩
    obtain ⟨near,s,hs,eq,q,hq,hm,rows,t,run,rep,valid,da⟩ := hx
    exact missing ⟨x,selected,⟨near,s,hs,eq,q,hq,hm,rows,t,run,rep,valid,da⟩,t,run,production selected run⟩
  · exact (prEvent_le_one _).trans (one_le_knowledgeSoundnessBound cap)

theorem signed_105 (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) (limit : Q ≤ 1032191) :
    Pr{let z ← Substitution.experiment A}[absent z] ≤ ((2 : ℝ≥0∞)⁻¹)^105 := by
  apply (signed_bound A Q budget).trans
  have h := LoggedDigest.query_cap (n := Q+16384) (by omega)
  convert h using 1
  simp only [knowledgeSoundnessBound,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,div_eq_mul_inv,ENNReal.inv_pow]
  norm_num
  ring

end AnnexC.AgreementStack
