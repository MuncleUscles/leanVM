import NativeGkrWordHistory
import WhirOpening

namespace AnnexC.GkrTransfer.Pow.RingBinding
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakGkr LeanVM.Wire
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- The nonce is checked before either eight-element challenge vector is drawn. -/
theorem ring_floor (pt sv : List E) : GrindFloor (ringSwitch pt sv) 13 := by
  change ∃ t, 13 ≤ Whir.batchGrindingBits + t ∧ GrindFloor _ t
  exact ⟨0,by decide,floor_zero _⟩

/-- At the pinned ring-switch entry, a false slice vector may still give a
true stacked opening for the chosen candidate. The real permutation verifier
charges one 13-bit nonce and then evaluates both eight-coordinate vectors. -/
theorem false_slices (prog : LeanIsaProgram) (sz : Sizes) (q : Column (verifierLayout prog sz).stackLog)
    (pt sv : List E) (hp : pt.length = sz.τ 5 + 6) (hs : sv.length = 64)
    (wrong : ¬slicesTrue (sz.τ 5) (qkOf (verifierLayout prog sz) q) pt sv)
    (st : VerifierProgramState) (log : Edges) (ground : st.sponge.ground = none)
    (fresh : ¬sharedCap log st.sponge.state) (length : log.length ≤ 2^128) (S : Strategy) (h : List Ev) :
    real (fun tw _ => indE (StackClaim.Holds _ (ringSwitchClaim (verifierLayout prog sz) tw.1 tw.2) q))
      (ringSwitch pt sv) st log ≤ (2:ℝ≥0∞)⁻¹^140 + (2:ℝ≥0∞)⁻¹^433 := by
  let pay := fun tw : E × (List E → E) => indE (StackClaim.Holds _ (ringSwitchClaim (verifierLayout prog sz) tw.1 tw.2) q)
  have main := Mirror.scaled (ringSwitch pt sv) (moves_ringSwitch pt sv) (noOpen_ringSwitch pt sv)
    ringCost 13 (costs_ringSwitch pt sv) (by decide) (ring_floor pt sv) pay (fun _ => indE_le_one _)
    (errE 2) (RingOpening.false_slices prog sz q pt sv hp hs wrong) st log ground fresh length S h
  apply main.trans
  refine add_le_add ?_ le_rfl
  simp only [errE, card_E, Nat.cast_pow, Nat.cast_ofNat]
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_div]

private theorem placed (prog : LeanIsaProgram) (s : Sizes) (c : ColumnClaim) (hc : c.column = qkeccak) :
    c.onStack (verifierLayout prog s) = some (c.stackClaim (verifierLayout prog s)) := by
  let layout := verifierLayout prog s
  have width := congrArg Placement.variableCount (ringLayoutHyp_verifierLayout prog s).placement
  change (layout.placement qkeccak).variableCount = s.τ 5 + 6 at width
  unfold ColumnClaim.onStack ColumnClaim.stackClaim Layout.placement
  rw [hc]
  cases e : (verifierLayout prog s).placements.getD qkeccak none with
  | none =>
    change ((layout.placements.getD qkeccak none).getD default).variableCount = _ at width
    rw [e] at width
    change 0 = s.τ 5 + 6 at width
    omega
  | some _ => rfl

/-- The suffix counts only runs that return from WHIR and exhaust both proof streams. -/
noncomputable def ended (event : List Verifier.StackClaim → Prop)
    (r : Option (List Verifier.StackClaim × VerifierProgramState) × Edges) :=
  r.1.elim 0 (fun z => indE (z.2.stream.isEmpty = true ∧ z.2.openings.isEmpty = true ∧ event z.1))

theorem ending_le (l : Layout) (rate : Nat) (prior : List ColumnClaim) (ood : Verifier.StackClaim)
    (r : Result) (s : VerifierProgramState) (log : Edges) (event : List Verifier.StackClaim → Prop)
    (keep : E × (List E → E) → Prop) (implies : ∀ tw, event (WhirOpening.claims l prior ood r tw) → keep tw) :
    mean ((Compile.run perm (RingOpening.finish l rate prior ood r) s).run log) (ended event) ≤
      real (fun tw _ => indE (keep tw)) (ringSwitch r.2.1 r.2.2) s log := by
  simp only [RingOpening.finish,real,VerifierProgram.bind_eq,VerifierProgram.pure_eq,Accepted.run_seq,StateT.run_bind,mean_seq]
  apply mean_le
  rintro ⟨_|⟨tw,t⟩,next⟩ _
  · simp [StateT.run_pure,mean_ret,ended,paid]
  · dsimp only
    rw [StateT.run_bind,mean_seq]
    apply mean_cap
    rintro ⟨_|⟨u,last⟩,done⟩
    · simp [StateT.run_pure,mean_ret,ended,paid]
    · simp only [Compile.run,StateT.run_pure,mean_ret,ended,paid,Option.elim_some]
      exact indE_mono fun yes => implies tw yes.2.2

/-- All Keccak column claims in a genuine return occur in the list submitted to
WHIR. Their stack equations are exactly their original column equations. -/
theorem columns_of_stack (prog : LeanIsaProgram) (sz : Sizes) (q : Column (verifierLayout prog sz).stackLog)
    (prior : List ColumnClaim) (ood : Verifier.StackClaim) (r : Result) (tw : E × (List E → E))
    (shape : ∀ c ∈ r.1, c.column = qkeccak ∧ c.point.length = sz.τ 5 + 6)
    (fits : RingOpening.allHold q (WhirOpening.claims (verifierLayout prog sz) prior ood r tw)) :
    ∀ c ∈ r.1, colTrue (sz.τ 5) (qkOf (verifierLayout prog sz) q) c := by
  intro c hc
  obtain ⟨key,len⟩ := shape c hc
  refine ⟨key,len,(qkHolds_iff prog sz q c key len).mp ?_⟩
  apply fits
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_filterMap.mpr
    ⟨c,List.mem_append_right _ hc,placed prog sz c key⟩))

/-- For an actual Keccak return and an arbitrary prior claim list, bound the
joint event that the full closing verifier accepts, the candidate satisfies
every stack claim, and its reported Keccak openings are false. -/
theorem false_opening (prog : LeanIsaProgram) (sz : Sizes) (q : Column (verifierLayout prog sz).stackLog)
    (P : Nat) (ht : sz.τ 5 = P+4) (inst out : List E) (dim : inst.length = P+4)
    (l : List Ev) (r : Result) (returned : (verifyKeccak (P+4) inst out).after l = some (.ret r))
    (rate : Nat) (prior : List ColumnClaim) (ood : Verifier.StackClaim)
    (st : VerifierProgramState) (log : Edges) (ground : st.sponge.ground = none)
    (fresh : ¬sharedCap log st.sponge.state) (length : log.length ≤ 2^128) (S : Strategy) (h : List Ev) :
    mean ((Compile.run perm (RingOpening.finish (verifierLayout prog sz) rate prior ood r) st).run log)
      (ended fun cs => RingOpening.allHold q cs ∧ ¬openings (sz.τ 5) (qkOf (verifierLayout prog sz) q) r) ≤
      (2:ℝ≥0∞)⁻¹^140 + (2:ℝ≥0∞)⁻¹^433 := by
  classical
  let layout := verifierLayout prog sz
  let col := qkOf layout q
  have points : ∀ c ∈ r.1, c.column = qkeccak ∧ c.point.length = sz.τ 5 + 6 := by
    simpa only [dim,ht] using (retOK_verifyKeccak (P+4) inst out l r returned)
  have lengths : r.2.1.length = sz.τ 5+6 ∧ r.2.2.length = 64 := by
    simpa only [dim,ht] using (retOK_verifyKeccak_point (P+4) inst out (by omega) dim l r returned)
  by_cases slices : slicesTrue (sz.τ 5) col r.2.1 r.2.2
  · apply le_trans (ending_le layout rate prior ood r st log _ (fun _ => False) ?_) ?_
    · rintro tw ⟨fits,bad⟩
      exact bad ⟨columns_of_stack prog sz q prior ood r tw points fits,slices⟩
    · unfold real
      apply mean_cap
      rintro ⟨_|⟨tw,t⟩,done⟩ <;> simp [paid,indE]
  · apply le_trans (ending_le layout rate prior ood r st log _ (fun tw => StackClaim.Holds _ (ringSwitchClaim layout tw.1 tw.2) q) ?_) ?_
    · intro tw yes
      exact yes.1 _ List.mem_cons_self
    · exact false_slices prog sz q _ _ lengths.1 lengths.2 slices st log ground fresh length S h

private def recorded (event : List Verifier.StackClaim → Prop)
    (r : Option (List Verifier.StackClaim × VerifierProgramState) × Edges) : Prop :=
  ∃ z, r.1 = some z ∧ z.2.stream.isEmpty = true ∧ z.2.openings.isEmpty = true ∧ event z.1

private theorem ended_eq (event : List Verifier.StackClaim → Prop)
    (p : Option (List Verifier.StackClaim × VerifierProgramState) × Edges) :
    ended event p = indE (recorded event p) := by
  rcases p with ⟨_|⟨cs,t⟩,log⟩
  · simp [ended,recorded,indE]
  · apply congrArg indE; apply propext
    constructor
    · intro yes; exact ⟨(cs,t),rfl,yes⟩
    · rintro ⟨z,seen,yes⟩
      cases Option.some.inj seen
      exact yes

/-- The word and proof continuation are fixed at this entry but may be selected
using the earlier transcript. The candidate itself may be picked after WHIR.
No honest opening is assumed in the event whose probability is bounded. -/
theorem candidate_openings (prog : LeanIsaProgram) (sz : Sizes) (P : Nat) (ht : sz.τ 5 = P+4)
    (inst out : List E) (dim : inst.length = P+4) (l : List Ev) (r : Result)
    (returned : (verifyKeccak (P+4) inst out).after l = some (.ret r))
    (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate) (word : Word)
    (prior : List ColumnClaim) (ood : Verifier.StackClaim) (st : VerifierProgramState)
    (log : Edges) (ground : st.sponge.ground = none) (fresh : ¬sharedCap log st.sponge.state)
    (length : log.length ≤ 2^128) (S : Strategy) (h : List Ev) :
    let layout := verifierLayout prog sz
    let C := LeanVM.Protocol.EndToEnd.Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) word
    mean ((Compile.run perm (RingOpening.finish layout rate prior ood r) st).run log)
      (ended fun cs => ∃ q ∈ C, RingOpening.allHold q cs ∧ ¬openings (sz.τ 5) (qkOf layout q) r) ≤
      (2:ℝ≥0∞)⁻¹^133 := by
  classical
  dsimp only
  let layout := verifierLayout prog sz
  let C := LeanVM.Protocol.EndToEnd.Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) word
  obtain ⟨finite,count⟩ := Whir.Params.candidates_facts adm word
  let N := finite.toFinset
  let run := (Compile.run perm (RingOpening.finish layout rate prior ood r) st).run log
  let ev := fun (q : Column layout.stackLog) cs => RingOpening.allHold q cs ∧ ¬openings (sz.τ 5) (qkOf layout q) r
  let one := (2:ℝ≥0∞)⁻¹^140 + (2:ℝ≥0∞)⁻¹^433
  have single (q : Column layout.stackLog) : mean run (fun p => indE (recorded (ev q) p)) ≤ one := by
    simp only [← ended_eq]
    exact false_opening prog sz q P ht inst out dim l r returned rate prior ood st log ground fresh length S h
  have sum := Candidates.expectation_union run N (fun q => recorded (ev q)) one (fun q _ => single q)
  apply le_trans _ (le_trans sum _)
  · apply mean_le
    intro p _
    rw [ended_eq]; apply indE_mono
    rintro ⟨z,seen,words,paths,q,inC,fits,bad⟩
    exact ⟨q,finite.mem_toFinset.mpr inC,z,seen,words,paths,fits,bad⟩
  · have size : N.card ≤ 127 := by
      change finite.toFinset.card ≤ 127
      rw [← Set.ncard_eq_toFinset_card _ finite]
      exact count.trans (CommittedSoundness.list_limit adm)
    apply (mul_le_mul_of_nonneg_right (show (N.card:ℝ≥0∞) ≤ 127 by exact_mod_cast size) zero_le).trans
    unfold one
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_pow,ENNReal.toReal_inv]

end AnnexC.GkrTransfer.Pow.RingBinding
