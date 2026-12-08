import NativeOodExecution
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

noncomputable def rootHistory (a b : Four) (lo hi : E) (dims : Nat × Nat)
    (hashes : Bytes → Option Digest256) : List Ev :=
  (a.words ++ b.words).map Ev.read ++ [.commit dims.1 dims.2
    (Rom.extract hashes (digestFromHalves (lo,hi)) dims.1 dims.2)]

theorem root_shape (a b : Four) (lo hi : E) (dims : Nat × Nat)
    (hashes : Bytes → Option Digest256) (μ rate : Nat) (adm : Whir.Admissible μ rate)
    (valid : commitShapeOf μ rate = some dims) :
    ShapeOK₀ μ rate (commits (rootHistory a b lo hi dims hashes)) := by
  let word := Rom.extract hashes (digestFromHalves (lo,hi)) dims.1 dims.2
  let e := Ev.commit dims.1 dims.2 word
  change ShapeOK₀ μ rate (commits ((a.words ++ b.words).map Ev.read ++ [e]))
  rw [show commits ((a.words ++ b.words).map Ev.read ++ [e]) = commits [e] from rfl]
  apply Whir.Params.shape_commitStack adm
  · intro ht w W eq
    change Ev.commit dims.1 dims.2 word = Ev.commit ht w W at eq
    injection eq with _ hw hW
    subst w
    subst W
    exact Rom.wellShaped_extract hashes (digestFromHalves (lo,hi)) dims.1 dims.2
  · simp [commitStack_eq,valid,Verifier.liftOption,VerifierProgram.readCommitment,
      VerifierProgram.bind_eq,VerifierProgram.bind,VerifierProgram.after,e]

private theorem mean_bind_le {A B : Type} (x : ProbComp A) (next : A → ProbComp B)
    (pay : B → ℝ≥0∞) (cap : ℝ≥0∞)
    (bound : ∀ a ∈ support x, mean (next a) pay ≤ cap) :
    mean (x >>= next) pay ≤ cap := by
  unfold mean
  rw [OracleComp.tsum_prEvent_bind_mul]
  calc
    _ ≤ ∑' a, Pr{let z ← x}[z=a] * cap := by
      apply tsum_le_tsum
      intro a
      by_cases ha : a ∈ support x
      · exact mul_le_mul_of_nonneg_left (bound a ha) zero_le
      · have zero := (OracleComp.prEvent_eq_zero_iff x (fun z => z = a)).2
          (fun z hz e => ha (e ▸ hz))
        change Pr{let z ← x}[z=a] * mean (next a) pay ≤ Pr{let z ← x}[z=a] * cap
        rw [zero,zero_mul,zero_mul]
    _ = _ := by rw [ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]

/-- In the actual seeded size/root prefix, the pre-existing oracle log alone
determines whether the nonce input is fresh. This carries the six-kernel
committed-stack bound through both header flushes and the outer seed call. -/
theorem seeded_commitment (prog : LeanIsaProgram) (s : Sizes) (ha : s.Admissible prog)
    (rate n : Nat) (adm : Whir.Admissible (verifierLayout prog s).stackLog rate)
    (height : (verifierLayout prog s).stackLog = n+1) (input : PublicInput)
    (iv : Digest256) (a b : Four) (lo hi nonce : E) (rest : List E) (os : List (List Opening))
    (rootShape : Nat × Nat) (hashes : Bytes → Option Digest256) (S : Strategy)
    (words : openingWords (verifierLayout prog s) rate (publicInputDigest input) S
      (rootHistory a b lo hi rootShape hashes))
    (sizes : sizesOf (bytecodeWords prog) (a.words ++ b.words) = some (verifierLayout prog s,rate))
    (valid : commitShapeOf (verifierLayout prog s).stackLog rate = some rootShape)
    (log : Edges) (H : Nat) (enough : log.length+3+n ≤ H) (room : H < population KeccakState)
    (fresh : ∀ u : KeccakState, Common.forwardLookup log (nonceInput u lo hi nonce) = none) :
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
      correction KeccakState H ^ (n+1) * (7648888 / (2:ℝ≥0∞)^143) + (n:ℝ≥0∞) * repeatCharge H := by
  let layout := verifierLayout prog s
  let d := publicInputDigest input
  let h := rootHistory a b lo hi rootShape hashes
  have shape := root_shape a b lo hi rootShape hashes layout.stackLog rate adm valid
  let C := Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) (wordOf (commits h) 0)
  let bad := fun (r : StackObservation) (_ : List Ev) => indE
    (¬∃ q ∈ C, allHold q r.2 ∧ ¬DerivedDigest.wrongReplay prog s q)
  let start := fun (u : KeccakState) =>
    (⟨rootSponge u lo hi,nonce::rest,os,[(digestFromHalves (lo,hi),rootShape)]⟩ : VerifierProgramState)
  let pay := fun (p : Option (List E × VerifierProgramState) × Edges) =>
    p.1.elim 0 (fun z => afterPoint layout rate computedBytecodeValue d S h z.1 bad)
  let runPoint := fun (u : KeccakState) => Compile.run perm (prefixProgram (n+1)) (start u)
  let budget := correction KeccakState H ^ (n+1) * (7648888 / (2:ℝ≥0∞)^143) + (n:ℝ≥0∞) * repeatCharge H
  have bound (p : KeccakState × Edges) (reachable : p ∈ support ((seededHeader iv d a b).run log)) :
      mean ((runPoint p.1).run p.2) pay ≤ budget := by
    have ⟨sz,look⟩ := seeded_log log iv d a b p reachable
    have zero := entry_zero (rootSponge p.1 lo hi) nonce n H p.2 (by change 2 ≠ 4; decide)
      ((look _ (nonce_tag ..)).trans (fresh p.1)) (by omega)
    have v := interpreted_commitment prog s ha rate n adm height input S h shape words
      (start p.1) nonce rest rfl rfl p.2 H room
    change mean ((runPoint p.1).run p.2) pay ≤
      entryException (rootSponge p.1 lo hi) nonce n H p.2 + budget at v
    simpa only [zero,zero_add] using v
  let code := bytecodeWords prog
  let progPrefix := (readAnnouncedSizes code).bind fun lr =>
    (commitStack lr.1.stackLog lr.2).bind fun _ => prefixProgram lr.1.stackLog
  let actual := fun seed => Compile.run perm progPrefix
    ⟨⟨seed,[],none⟩,a.words ++ b.words ++ lo :: hi :: nonce :: rest,os,[]⟩
  have core (seed : KeccakState) : actual seed =
      (headerDraws seed a b >>= runPoint) := by
    have eq := run_header perm code a b (layout,rate) rootShape sizes valid seed
      lo hi (nonce::rest) os (fun lr => prefixProgram lr.1.stackLog)
    change actual seed = (do
      let u ← perm (headerInput seed a)
      let v ← perm (headerInput u b)
      Compile.run perm (prefixProgram layout.stackLog) (start v)) at eq
    rw [show layout.stackLog = n+1 from height] at eq
    exact eq.trans (by simp only [headerDraws,bind_assoc,runPoint])
  change mean (((perm (seedInput iv d) >>= actual) : M _).run log) pay ≤ budget
  rw [funext core]
  rw [show (perm (seedInput iv d) >>= fun seed => headerDraws seed a b >>= runPoint) =
    (seededHeader iv d a b >>= runPoint) by simp only [seededHeader,bind_assoc]]
  rw [StateT.run_bind]
  exact mean_bind_le _ _ _ _ bound

end AnnexC.OodEntry
