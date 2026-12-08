import NativeGkrAuthenticated

namespace AnnexC.GkrTransfer.Pow.WhirSearchBinding
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.BusFloor
open RootQueries OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

/-- Every forward query can add at most one edge, including if its input is
chosen by the entire preceding computation. -/
theorem length_bound {A : Type} (p : OracleComp Forward A) (N : Nat)
    (cost : IsTotalQueryBound p N) (old : Edges) (z : A × Edges)
    (seen : z ∈ support ((simulateQ (spec:=Forward) perm p).run old)) :
    z.2.length ≤ old.length + N := by
  induction p using OracleComp.inductionOn generalizing N old with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure,mem_support_pure_iff] at seen
    subst z; exact Nat.le_add_right _ _
  | query_bind x k ih =>
    rw [isTotalQueryBound_query_bind_iff] at cost
    have qsim : simulateQ (spec:=Forward) perm (liftM (OracleSpec.query (spec:=Forward) x) : OracleComp Forward KeccakState) = perm x := by simp [OracleSpec.query]
    simp only [simulateQ_bind,qsim,StateT.run_bind,mem_support_bind_iff] at seen
    obtain ⟨v,hv,tail⟩ := seen
    have len := (forward_log old x v hv).1
    have next := ih v.1 (N-1) (cost.2 v.1) v.2 tail
    have pos := cost.1
    omega

private abbrev H := 2^61
private abbrev Q := 2^60
private theorem room : H < population KeccakState := by rw [state_count]; norm_num [H]
private theorem correction_bound : correction KeccakState H ≤ 2 := by
  rw [correction,state_count]
  apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by finiteness) (by norm_num [H])) (by finiteness)).mp
  norm_num [H,ENNReal.toReal_div,ENNReal.toReal_natCast]

/-- A verifier opening phase consists of an ordered vector of authenticated
leaves for its supplied positions. Any such phase in the final available hash
table should agree with the entire word extracted when the root was chosen. -/
noncomputable def mismatch (old last : Edges) (root : Digest256) (ht w : Nat) : Prop :=
  ∃ (ps : List Nat) (phase : List Opening) (rs : List (List K)),
    openPhaseWithHash (m:=Option) (RootWord.hashAt last) root ht w ps phase = some (some rs) ∧
    rs ≠ ps.map (fun q => Rom.extract (RootWord.hashAt old) root ht w (q % 2^ht))

private theorem all_rows (old last : Edges) (root : Digest256) (ht w : Nat)
    (good : RootSeparation.Safe last)
    (stable : Rom.extract (RootWord.hashAt old) root ht w = Rom.extract (RootWord.hashAt last) root ht w) :
    ∀ (ps : List Nat) (os : List Opening) {rows : List (List K)} {rest : List Opening},
      openAllWithHash (m:=Option) (RootWord.hashAt last) root ht w ps os = some (some (rows, rest)) →
      rows = ps.map (fun q => Rom.extract (RootWord.hashAt old) root ht w (q % 2^ht))
  | [], os, rows, rest, h => by
    simp only [openAllWithHash,pure,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | _::_, [], _, _, h => by simp [openAllWithHash,pure] at h
  | q::qs,o::os,rows,rest,h => by
    simp only [openAllWithHash,bind,Option.bind_eq_some_iff] at h
    obtain ⟨b,hb,h⟩ := h
    cases b
    · simp [pure] at h
    · simp only [↓reduceIte,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
      obtain ⟨r,hr,hrows⟩ := h
      rcases r with _|⟨rows',rest'⟩
      · simp at hrows
      · simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hrows
        rw [← hrows.1,List.map_cons,RootLeaf.bound_leaf _ _ _ _ _ q o (RootSeparation.separated good) stable hb,
          all_rows old last root ht w good stable qs os hr]

private theorem phase_rows (old last : Edges) (root : Digest256) (ht w : Nat) (good : RootSeparation.Safe last)
    (stable : Rom.extract (RootWord.hashAt old) root ht w = Rom.extract (RootWord.hashAt last) root ht w) :
    ¬ mismatch old last root ht w := by
  rintro ⟨ps,os,rows,h,ne⟩
  unfold openPhaseWithHash at h
  split at h
  · simp only [bind,Option.bind_eq_some_iff] at h
    obtain ⟨o,ho,h⟩ := h
    rcases o with _|⟨rs,rest⟩
    · simp [pure] at h
    · simp only [pure,Option.some.injEq] at h
      exact ne (h ▸ all_rows old last root ht w good stable ps os ho)
  · simp [pure] at h

private theorem after_cut {A : Type} (p : OracleComp Forward A) (old : Edges)
    (root : Digest256) (ht w : Nat) (cost : IsTotalQueryBound p Q)
    (len : old.length ≤ Q) (ok : RootSeparation.Safe old) :
    mean ((simulateQ (spec:=Forward) perm p).run old) (fun z => Rom.ind (mismatch old z.2 root ht w)) ≤
      (Q:ℝ≥0∞)*(correction KeccakState H*RootSeparation.charge H) +
      (Q:ℝ≥0∞)*(correction KeccakState H*RootBoundary.charge Q) := by
  let live := (simulateQ (spec:=Forward) perm p).run old
  let collisionRisk := fun z : A × Edges => Rom.ind (¬ RootSeparation.Safe z.2)
  let changed := fun z : A × Edges => Rom.ind (Rom.extract (RootWord.hashAt old) root ht w ≠ Rom.extract (RootWord.hashAt z.2) root ht w)
  have fits : old.length+Q ≤ H := (Nat.add_le_add_right len Q).trans (by decide)
  have cover (z : A × Edges) : Rom.ind (mismatch old z.2 root ht w) ≤ collisionRisk z + changed z := by
    by_cases good : RootSeparation.Safe z.2
    · by_cases eq : Rom.extract (RootWord.hashAt old) root ht w = Rom.extract (RootWord.hashAt z.2) root ht w
      · rw [Rom.ind_of_not (phase_rows old z.2 root ht w good eq)]; exact zero_le
      · rw [show changed z = 1 from Rom.ind_of eq]; exact (Rom.ind_le_one _).trans le_add_self
    · rw [show collisionRisk z = 1 from Rom.ind_of good]; exact (Rom.ind_le_one _).trans le_self_add
  have mono : RootBoundary.charge old.length ≤ RootBoundary.charge Q := by
    unfold RootBoundary.charge; gcongr
  apply (mean_le live (fun z _ => cover z)).trans
  simp only [mean,mul_add,tsum_add]
  apply add_le_add (RootSeparation.chance p Q H cost old ok fits room)
  exact (RootQueries.changed_word p old root ht w Q H cost fits room).trans (by gcongr)

/-- Two adaptive forward-oracle stages on one permutation. After the first,
the root, dimensions and the whole remaining computation may be chosen from
the public query log. An ordered WHIR opening phase may be selected after all
the later queries. Each stage has a budget of 2^60 forward permutation calls. -/
theorem search {A B : Type} (before : OracleComp Forward A) (cost : IsTotalQueryBound before Q)
    (afterQ : A × Edges → OracleComp Forward B) (bounded : ∀ z, IsTotalQueryBound (afterQ z) Q)
    (root : A × Edges → Digest256) (dims : A × Edges → Nat × Nat) :
    mean ((simulateQ (spec:=Forward) perm before).run []) (fun z =>
      mean ((simulateQ (spec:=Forward) perm (afterQ z)).run z.2) (fun last =>
        Rom.ind (mismatch z.2 last.2 (root z) (dims z).1 (dims z).2))) ≤ (2:ℝ≥0∞)⁻¹^131 := by
  let start := (simulateQ (spec:=Forward) perm before).run []
  let first := (Q:ℝ≥0∞)*(correction KeccakState H*RootSeparation.charge H)
  let second := (Q:ℝ≥0∞)*(correction KeccakState H*RootBoundary.charge Q)
  let collisionRisk := fun z : A × Edges => Rom.ind (¬RootSeparation.Safe z.2)
  have ok : RootSeparation.Safe [] := by constructor <;> simp
  have hit : mean start collisionRisk ≤ first := RootSeparation.chance before Q H cost [] ok (by decide) room
  refine le_trans (mean_le start (g:=fun z => first+second+collisionRisk z) ?_) ?_
  · intro z hz
    by_cases good : RootSeparation.Safe z.2
    · exact (after_cut _ _ _ _ _ (bounded z) (length_bound before Q cost [] z hz) good).trans le_self_add
    · rw [show collisionRisk z = 1 from Rom.ind_of good]
      exact (mean_cap _ _ 1 (fun _ => Rom.ind_le_one _)).trans le_add_self
  · unfold mean
    simp only [mul_add,tsum_add,ENNReal.tsum_mul_right,OracleComp.tsum_prEvent_eq_one,one_mul]
    apply (add_le_add (le_refl (first+second)) hit).trans
    dsimp only [first,second]
    have corr := correction_bound
    apply le_trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right corr zero_le) zero_le))
    unfold RootSeparation.charge RootBoundary.charge
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    repeat first | rw [ENNReal.toReal_add (by finiteness) (by finiteness)] | rw [ENNReal.toReal_mul]
    norm_num [H,Q,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast]

/-- The post-commitment search supplies the bytes for the real verifier.
Both its own forward calls and the actual verifier's calls extend the
precommitment log. Authentication phases and positions can be chosen last. -/
theorem verifier_search {A : Type} (before : OracleComp Forward A) (cost : IsTotalQueryBound before Q)
    (prover : A × Edges → OracleComp Forward Proof)
    (bounded : ∀ z, IsTotalQueryBound (prover z) (Q-RootVerifier.calls))
    (prog : A × Edges → LeanIsaProgram) (input : A × Edges → PublicInput)
    (root : A × Edges → Digest256) (dims : A × Edges → Nat × Nat) :
    mean ((simulateQ (spec:=Forward) perm before).run []) (fun z =>
      mean ((simulateQ (spec:=Forward) perm (prover z)).run z.2) (fun v =>
        mean ((leanVmVerifier perm (prog z) (input z) v.1).run v.2) (fun last =>
          Rom.ind (mismatch z.2 last.2 (root z) (dims z).1 (dims z).2)))) ≤ (2:ℝ≥0∞)⁻¹^131 := by
  let suffix := fun z => prover z >>= fun proof => RootVerifier.raw (prog z) (input z) proof
  have fits (z) : IsTotalQueryBound (suffix z) Q := by
    have sum := isTotalQueryBound_bind (bounded z) (fun proof => RootVerifier.verifier_budget (prog z) (input z) proof)
    exact sum.mono (by decide)
  have h := search before cost suffix fits root dims
  simpa only [suffix,simulateQ_bind,StateT.run_bind,mean_seq,RootVerifier.native_run] using h

end AnnexC.GkrTransfer.Pow.WhirSearchBinding
