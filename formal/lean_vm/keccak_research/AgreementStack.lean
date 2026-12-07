import LoggedDigest
import LeanVM.Protocol.Whir.Params.DescentCheck
import LeanVM.Protocol.Extraction.Halting

/-! Retain the actual level-zero stack chosen by the pinned agreement-set
extractor. The execution-only interface discards this intermediate value.
The descent and the commitment reconstruction below use the original functions
from leanVM@d3228718029c792de015f75f469624ba2ac8f080. -/
namespace AnnexC.AgreementStack

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom Polynomial

private theorem near_tuple (P : LevelCode) {μ R : Nat} (hμ : laneBits ≤ μ)
    (hk : P.κ = μ - laneBits) (hr : P.R = R) (hl : P.ℓ = laneBits)
    (hd : P.deg < P.thr 0) (cs : List (Nat × Nat × Word)) (T : (Fin P.ℓ → Bool) → E[X])
    (degree : DegLE P.deg T)
    (agree : P.thr 0 ≤ (agreeT P.dom T (rowsOf P.ℓ (laneO 0 cs P.n))).card) :
    Sound.tupleStack hμ (hl ▸ T) ∈ Candidates μ R (P.thr 0) (wordOf cs 0) := by
  obtain ⟨κ,rate,lanes,A,small,hR⟩ := P
  dsimp only at hk hr hl hd degree agree ⊢
  subst hk hr hl
  obtain ⟨q,hq,blocks⟩ := exists_candidate_of_tuple hμ small hd cs T degree agree
  rwa [Sound.tupleStack_eq hμ blocks]

/-- The tuple actually selected by descent agrees with the first committed word
at the deployed threshold and passes the supplied semantic predicate. -/
theorem selected_near {μ R : Nat} (h : Whir.Admissible μ R) (D : NearDecoder)
    (Bad : Column μ → Prop) (tr : WhirTrace) (cs : List (Nat × Nat × Word))
    (good : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr cs) :
    ∃ m T, descendTrace D (codesOf μ R) cs tr 0 = some ⟨m,T⟩ ∧
      ∃ (hm : m = laneBits) (hμ : laneBits ≤ μ),
        Sound.tupleStack hμ (hm ▸ T) ∈ Candidates μ R (thr0Of μ R) (wordOf cs 0) ∧
        ¬ Bad (Sound.tupleStack hμ (hm ▸ T)) := by
  obtain ⟨level,rest,f⟩ := level0Facts (shapeOK_of_admissible h)
  have hl : (codesOf μ R 0).ℓ = laneBits := by rw [← f.hA.head.1,f.hℓ]
  obtain ⟨T,ret,pred,agree⟩ := descendTrace_of_traceGood D _ cs
    (fun i j lo hi => codesOf_thr h i j lo hi) tr 0 _ good
  obtain ⟨deg,agree⟩ := agree (by rw [hl]; decide) (deployedBounds (shapeOK_of_admissible h) 0).hA
  refine ⟨_,T,ret,hl,f.hμ,?_,?_⟩
  · rw [← f.hthr₀]
    exact near_tuple _ f.hμ f.hκ₀ f.hR₀ hl f.hthr cs T deg agree
  · simp only [lvl0Pred] at pred
    push Not at pred
    obtain ⟨_,q,blocks,goodq⟩ := pred
    rwa [Sound.tupleStack_eq f.hμ blocks]

structure Selection where
  layout : Verifier.Layout
  rate : Nat
  word : Word
  stack : Column layout.stackLog

/-- Save the replay's layout and committed word alongside the tuple which the
original extractor otherwise sends straight to candidateExecution. -/
noncomputable def select (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (H : Bytes → Option Digest256) (keys : List Bytes) (F : KeccakState → Option KeccakState)
    (π : Proof) : Option Selection := do
  let seed ← (leanVmSeed (bytecodeWords prog) (publicInputDigest input)).run H F
  let r ← replayU F (Sound.leanVmProgramCut (bytecodeWords prog) (publicInputDigest input))
    (Sound.startState π seed)
  let L := r.1.2.1.1
  let rate := r.1.2.1.2
  let cs := r.2.roots.map fun x => (x.2.1,x.2.2,Extraction.committedWordC H keys x.1 x.2.1 x.2.2)
  if hμ : laneBits ≤ L.stackLog then
    if 2^(L.stackLog-laneBits) ≤ (codesOf L.stackLog rate 0).n then
      let T ← descendTrace D (codesOf L.stackLog rate) cs r.1.2.2 0
      if hm : T.1 = laneBits then
        return ⟨L,rate,wordOf cs 0,Sound.tupleStack hμ (hm ▸ T.2)⟩
      else none
    else none
  else none

def execution (prog : LeanIsaProgram) (input : PublicInput) (x : Selection) :=
  Extraction.candidateExecution prog input x.layout x.stack.values

theorem project (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (H : Bytes → Option Digest256) (keys : List Bytes) (F : KeccakState → Option KeccakState)
    (π : Proof) :
    (select D prog input H keys F π).bind (execution prog input) =
      Sound.extractAS D prog input H keys F π := by
  unfold select Sound.extractAS
  simp only [Bind.bind,Option.bind_assoc]
  congr 1
  funext seed
  congr 1
  funext r
  split <;> try rfl
  split <;> try rfl
  rw [Option.bind_assoc]
  congr 1
  funext T
  split <;> rfl

private theorem run_is_represented {prog : LeanIsaProgram} {input : PublicInput} {κ : Nat}
    {w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)} {t : Execution prog}
    (rep : AssignmentRepresents w t) (v : ValidExecution prog input t) :
    Extraction.haltingRun prog (imageOf w.data).2 = some t := by
  obtain ⟨k,image,steps⟩ := t
  obtain ⟨width,cells,-⟩ := rep
  generalize imageOf w.data = p at width cells ⊢
  obtain ⟨k',mem⟩ := p
  dsimp only at width cells ⊢
  subst width
  obtain rfl : mem = image := funext fun i => cells i i.isLt
  exact Halting.haltingRun_eq_some_iff.mpr ⟨steps,rfl,v.2⟩

theorem represented {prog : LeanIsaProgram} {input : PublicInput} {s : Sizes}
    {q : Column (leanIsaμ prog s)} (hs : s.Admissible prog)
    (hm : M3Holds (leanIsaInstance prog s) input q) :
    ∃ t, Extraction.candidateExecution prog input (verifierLayout prog s) q.values = some t ∧
      AssignmentRepresents (witnessOf prog s q) t ∧ ValidExecution prog input t := by
  obtain ⟨t,rep,valid⟩ := execution_of_extracted hs hm
  have hr := run_is_represented rep valid
  rw [Sound.haltingRun_imageOf s hs.2.1 q] at hr
  refine ⟨t,?_,rep,valid⟩
  rw [Halting.candidateExecution_eq, Halting.haltingRunC_eq_of_extracted hs hm, hr]
  exact Option.filter_eq_some_iff.mpr ⟨rfl,(Halting.boundaryOK_iff input t).mpr valid.1⟩


/-- The selected word, stack and execution have a joint semantic interpretation.
The stack is compared to the level-zero word reconstructed on the adversary's
answers, and its own execution is obtained by the pinned execution routine. -/
def Explains (prog : LeanIsaProgram) (input : PublicInput) (x : Selection) : Prop :=
  x.stack ∈ Candidates x.layout.stackLog x.rate (thr0Of x.layout.stackLog x.rate) x.word ∧
  ∃ (s : Sizes), s.Admissible prog ∧ ∃ (h : x.layout = verifierLayout prog s)
    (q : Column (leanIsaμ prog s)), q = toI prog s (h ▸ x.stack) ∧
    M3Holds (leanIsaInstance prog s) input q ∧
    ¬ DerivedDigest.wrongReplay prog s (fromI prog s q) ∧
    ∃ t, execution prog input x = some t ∧ AssignmentRepresents (witnessOf prog s q) t ∧
      ValidExecution prog input t ∧ (prog = Guest.guestProgram → MainDaHash.BindsVisits t)

open LeanVM.Protocol.EndToEnd.Sound
variable {X : Type} {σs : Seeds X}

/-- Strengthens the pinned extraction lemma at AgreementExtractor.lean:764–853.
Its hypotheses are exactly the upstream ROM good-event conditions. -/
theorem select_good (D : NearDecoder) {ℓ ℓ₀ : Log} {prog : LeanIsaProgram}
    {input : PublicInput} {π : Proof} (hf : ¬ Fail σs ℓ) (hpre : ℓ₀ <+: ℓ)
    (hv : Rom.verify (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hG : stmtG openingIface prog input (extractedHistory (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π))
    (hav : ∀ seed, (leanVmSeed (bytecodeWords prog) (publicInputDigest input)).run
      (lookH ℓ) (lookF ℓ) = some seed →
      Avail (bytecodeWords prog) (publicInputDigest input) π ℓ ℓ₀.length seed)
    (hroots : ¬ RootsAnswered (bytecodeWords prog) (publicInputDigest input) π ℓ₀ ℓ)
    {keys : List Bytes} (hkeys : Extraction.MerkleProofs.KeysCover (lookH ℓ₀) keys) :
    ∃ x, select D prog input (lookH ℓ₀) keys (lookF ℓ₀) π = some x ∧
      Explains prog input x := by
  have hℓ₀ : ℓ₀ = ℓ.take ℓ₀.length := List.prefix_iff_eq_take.mp hpre
  have hinj : Extraction.MerkleProofs.AnswersInj (lookH ℓ₀) := by
    rw [hℓ₀]; exact answersInj_lookH (not_fail_take hf _)
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨hseedk, hink⟩ := hav seed hseed
  rw [← hℓ₀] at hseedk hink
  obtain ⟨d, hxg⟩ := xrun_leanVmProgramG hx
  obtain ⟨s₁, h₁, -, hrep, hcomm, -⟩ := replayU_cut (F' := lookF ℓ₀) hxg (by rfl) hink
  have hrep' : replayU (lookF ℓ₀) (leanVmProgramCut (bytecodeWords prog) (publicInputDigest input))
      (startState π seed) = some ((true, d), s₁) := hrep
  -- The good run's data.
  obtain ⟨l, hl, hafter, -⟩ := xrun_after _ _ _ _ _ hxg
  rw [List.nil_append] at hl
  obtain ⟨hadm, hT⟩ := hG d (by rw [hl]; exact hafter)
  obtain ⟨hlay, hs, hwadm⟩ := hadm.choose_spec
  set s0 := hadm.choose
  -- At most `rootCap` roots.
  have hlen : s₁.roots.length ≤ rootCap := by
    have h2 := commits_length_le_of_costs
      (costLE_leanVmProgram (bytecodeWords prog) (publicInputDigest input))
      (after_extractedHistory (lookH ℓ) (lookF ℓ) hv).1
    rw [hcomm, List.length_map] at h2
    unfold rootCap
    omega
  have hRR : replayRoots (bytecodeWords prog) (publicInputDigest input) π ℓ₀ =
      s₁.roots.map (·.1) := by
    simp only [replayRoots, hseedk, Option.bind_some, hrep', Option.map_some, Option.getD_some]
    exact List.take_of_length_le (by rw [List.length_map]; exact hlen)
  -- The words are the history's.
  have hcs : commits (extractedHistory (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π) =
      s₁.roots.map fun x ↦ (x.2.1, x.2.2, Extraction.committedWordC (lookH ℓ₀) keys x.1 x.2.1 x.2.2) := by
    rw [hcomm]
    refine List.map_congr_left fun x hx ↦ ?_
    have hr : ∀ y, Sum.inl (y, x.1) ∉ ℓ.drop ℓ₀.length := fun y hy ↦
      hroots ⟨x.1, by rw [hRR]; exact List.mem_map_of_mem hx, y, hy⟩
    rw [Extraction.MerkleProofs.committedWordC_eq hinj hkeys, hℓ₀,
      committedWord_eq hf hr x.2.1 x.2.2]
  rw [hcs] at hT
  -- The descent.
  have hwadm' : Whir.Admissible (μs prog s0) d.1.2 := by rw [μs, ← hlay]; exact hwadm
  have hT' : traceGood (codesOf (μs prog s0) d.1.2) 0 (lvl0Pred (μs prog s0) (badOf prog input s0))
      d.2 (s₁.roots.map fun x ↦
        (x.2.1, x.2.2, Extraction.committedWordC (lookH ℓ₀) keys x.1 x.2.1 x.2.2)) := hT
  obtain ⟨m,T,hdesc,hm,hμ,near,hnb⟩ := selected_near hwadm' D _ d.2 _ hT'
  let q := tupleStack hμ (hm ▸ T)
  have hM : M3Holds (leanIsaInstance prog s0) input (toI prog s0 q) := not_not.mp hnb
  obtain ⟨t,hct,rep,valid⟩ := represented hs hM
  rw [toI,candidateExecution_cast] at hct
  have hn : 2 ^ (μs prog s0 - laneBits) ≤ (codesOf (μs prog s0) d.1.2 0).n := by
    obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible hwadm')
    rw [LevelCode.n, F.hκ₀]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  simp only [μs] at hdesc hμ hn
  let W := wordOf (s₁.roots.map fun x => (x.2.1,x.2.2,
    Extraction.committedWordC (lookH ℓ₀) keys x.1 x.2.1 x.2.2)) 0
  refine ⟨⟨verifierLayout prog s0,d.1.2,W,q⟩, ?_, ?_⟩
  · simp only [select, Bind.bind, hseedk, Option.bind_some, hrep']
    rw [hlay, dite_eq_left hμ, ite_eq_left hn, hdesc, Option.bind_some, dite_eq_left hm]
    rfl
  · exact ⟨near,s0,hs,rfl,toI prog s0 q,rfl,hM,
      fun bad => DerivedDigest.invalid_of_wrong_replay _ _ _ bad (LoggedDigest.region hM),
      t,hct,rep,valid,fun hp => by subst prog; exact MainDaHash.valid_binds valid⟩

end AnnexC.AgreementStack
