import NativeGkrPowCharged
import SubmittedGrind

namespace AnnexC.GkrTransfer.Pow.Mirror
open AnnexC.GkrTransfer
open B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath
local notation "treeEval" => B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.evaluate
local notation "PnpTree" => B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.Tree
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakGkr
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive AnnexC.VerifierBound
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 600000


/-- Unfold the executable scalar verifier on the supplied tape. An ordinary
squeeze has width zero. A successful grind exposes the same cached challenge
at the next squeeze and a rejected or truncated tape has zero payoff. -/
noncomputable def tree {A : Type} (pay : A → ℝ≥0∞) :
    VerifierProgram A → List E → Option E → PnpTree E
  | .ret a, _, _ => .stop (pay a)
  | .read k, x::xs, none => tree pay (k x) xs none
  | .sample k, xs, none => .branch 0 fun c => tree pay (k c) xs none
  | .sample k, xs, some c => tree pay (k c) xs none
  | .grind b k, _::xs, none => .branch b fun c => tree pay k xs (some c)
  | _, _, _ => .reject

private theorem same_average (i j : Fintype E) (f : E → ℝ≥0∞) :
    ((@Fintype.card E i : Nat):ℝ≥0∞)⁻¹ * (@Finset.univ E i).sum f =
      ((@Fintype.card E j : Nat):ℝ≥0∞)⁻¹ * (@Finset.univ E j).sum f := by
  cases Subsingleton.elim i j
  rfl

theorem charged_eq {A : Type} (pay : A → ℝ≥0∞) (p : VerifierProgram A)
    (xs : List E) (g : Option E) :
    treeEval true (tree pay p xs g) = idealPow (fun a _ => pay a) p xs g := by
  induction p generalizing xs g with
  | ret | fail | commit | query => rfl
  | read k ih =>
    cases xs with
    | nil => rfl
    | cons x xs => cases g with
      | none => exact ih x xs none
      | some _ => rfl
  | sample k ih => cases g with
    | some c => exact ih c xs none
    | none =>
      simp only [tree,B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.evaluate,idealPow,ite_true,pow_zero,one_mul,avgE,ih]
      exact same_average _ _ _
  | grind b k ih =>
    cases xs with
    | nil => rfl
    | cons x xs => cases g with
      | some _ => rfl
      | none =>
        simp only [tree,B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.evaluate,idealPow,ite_true,avgE,ih]
        exact congrArg (fun z => (2:ℝ≥0∞)⁻¹^b * z) (same_average _ _ _)

private theorem smaller {t : PnpTree E} {a b : Nat} (high : AtLeast t a) (le : b ≤ a) : AtLeast t b := by
  induction t generalizing a b with
  | stop v => change a=0 at high; change b=0; omega
  | reject => trivial
  | branch w k ih => exact fun c => ih c (high c) (Nat.sub_le_sub_right le _)

theorem tree_floor {A : Type} (pay : A → ℝ≥0∞) (p : VerifierProgram A) (w : Nat) (floor : GrindFloor p w)
    (xs : List E) (g : Option E) : AtLeast (tree pay p xs g) w := by
  induction p generalizing w xs g with
  | ret => exact floor
  | fail | commit | query => trivial
  | read k ih =>
    cases xs with
    | nil => trivial
    | cons x xs => cases g with
      | some _ => trivial
      | none => exact ih x w (floor x) xs none
  | sample k ih => cases g with
    | some c => exact ih c w (floor c) xs none
    | none => exact fun c => ih c w (floor c) xs none
  | grind b k ih =>
    cases xs with
    | nil => trivial
    | cons x xs => cases g with
      | some _ => trivial
      | none =>
        obtain ⟨m,le,rest⟩ := floor
        exact fun c => smaller (ih m rest xs (some c)) (by omega)

noncomputable def free {A : Type} (pay : A → ℝ≥0∞) (p : VerifierProgram A) (xs : List E) (g : Option E) :=
  treeEval false (tree pay p xs g)
private theorem free_sample {A : Type} (pay : A → ℝ≥0∞) (k : E → VerifierProgram A) (xs : List E) :
    free pay (.sample k) xs none = avgE (fun c => free pay (k c) xs none) := by
  simp only [free,tree,B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.evaluate,Bool.false_eq_true,ite_false,one_mul,avgE]
  exact same_average _ _ _

private theorem free_grind {A : Type} (pay : A → ℝ≥0∞) (k : VerifierProgram A) (b : Nat) (x : E) (xs : List E) :
    free pay (.grind b k) (x::xs) none = avgE (fun c => free pay k xs (some c)) := by
  simp only [free,tree,B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.evaluate,Bool.false_eq_true,ite_false,one_mul,avgE]
  exact same_average _ _ _

private def takesWord : Ev → Bool
  | .read _ | .grind _ => true
  | _ => false

private def used (h : List Ev) : Nat := h.countP takesWord

private def fromTape (S : Strategy) (tape : List E) (base : Nat) : Strategy :=
  {S with msg := fun h => (tape.drop (used h - base)).headD 0}

private theorem nextWord {A : Type} (tape : List A) (n : Nat) :
    tape.drop (n+1) = (tape.drop n).tail := by
  induction n generalizing tape with
  | zero => cases tape <;> rfl
  | succ n ih => cases tape with
    | nil => simp
    | cons x xs => simpa only [List.drop_succ_cons] using ih xs

private theorem cached_free {A : Type} (pay : A → ℝ≥0∞) (k : VerifierProgram A) (xs : List E)
    (next : k.StartsSample (fun _ => False)) : avgE (fun c => free pay k xs (some c)) = free pay k xs none := by
  cases k with
  | sample =>
    simp only [free,tree,B_ee6ecca885782c444a206af5329c7893c0fe1c24b7641ccd4ce93372b5399c64.AnnexC.GrindPath.evaluate,Bool.false_eq_true,ite_false,one_mul,avgE]
    exact same_average _ _ _
  | ret | fail | read | grind | commit | query => exact next.elim

/-- The nonces occupy tape positions. Only a fresh field challenge contributes
randomness in the interactive game, including the sample just after a grind. -/
private theorem tape_bound {A : Type} (S : Strategy) (pay : A → ℝ≥0∞) (tape : List E) (base : Nat)
    (p : VerifierProgram A) (allowed : WithGrind p)
    (moves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) p)
    (h : List Ev) (begun : base ≤ used h) :
    free pay p (tape.drop (used h-base)) none ≤
      expect (fromTape S tape base) p h (fun a _ => pay a) := by
  induction p generalizing h with
  | ret | fail => exact le_rfl
  | commit | query => exact allowed.elim
  | sample k ih =>
    rw [free_sample]
    apply avgE_mono
    intro x
    have same : used (h++[.sample x]) = used h := by simp [used,takesWord,List.countP_append]
    have q := ih x (allowed x) (moves x) (h++[.sample x]) (by omega)
    rw [same] at q
    exact q
  | read k ih =>
    cases t : tape.drop (used h-base) with
    | nil => exact zero_le
    | cons x xs =>
      have chosen : (fromTape S tape base).msg h = x := by
        change (tape.drop (used h-base)).headD 0 = x
        rw [t]; rfl
      change _ ≤ expect _ (k ((fromTape S tape base).msg h)) (h++[.read ((fromTape S tape base).msg h)]) _
      rw [chosen]
      have count : used (h++[.read x]) = used h + 1 := by simp [used,takesWord,List.countP_append]
      have next : used (h++[.read x])-base = used h-base+1 := by omega
      have tail := ih x (allowed x) (moves x) (h++[.read x]) (by omega)
      rwa [next,nextWord,t,List.tail_cons] at tail
  | grind b k ih =>
    cases t : tape.drop (used h-base) with
    | nil => exact zero_le
    | cons nonce xs =>
      rw [free_grind,cached_free _ _ _ moves.2.1]
      have count : used (h++[.grind b]) = used h + 1 := by simp [used,takesWord,List.countP_append]
      have next : used (h++[.grind b])-base = used h-base+1 := by omega
      have tail := ih allowed.2 moves.2.2 (h++[.grind b]) (by omega)
      rwa [next,nextWord,t,List.tail_cons] at tail

attribute [local irreducible] verifyKeccak

open AnnexC.Native LeanVM.Protocol.KeccakHash

/-- At a fresh entry, sample the instance coordinates on the same permutation as
the complete pinned Keccak verifier. The fixed candidate column and claimed
output table reconstruct a padded Ethereum message with an incorrect digest.
Success requires both final openings to be true for that same column. -/
theorem native_bundle_bound (P : Nat) (admitted : P+4 ≤ 23) (col : Nat → K) (out : Nat → KeccakState)
    (path : List (Fin (2^(P+4)))) {message : List UInt8} {digest : Digest256}
    (replay : Trace.replay message (path.map (row (P+4) col out)) = some digest)
    (wrong : digest ≠ keccak256 message) (s : VerifierProgramState) (log : Edges)
    (ground : s.sponge.ground = none) (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (S : Strategy) (h : List Ev) :
    let V := (VerifierProgram.sampleChallenges (P+4)).bind (fun inst =>
      verifyKeccak (P+4) inst (reported (P+4) out inst))
    real (fun r _ => indE (openings (P+4) col r)) V s log ≤
      (2:ℝ≥0∞)⁻¹ ^ 153 := by
  let V := (VerifierProgram.sampleChallenges (P+4)).bind (fun inst =>
    verifyKeccak (P+4) inst (reported (P+4) out inst))
  let pay := fun r => indE (openings (P+4) col r)
  have noOpen : LeanVM.Wire.NoOpen V := LeanVM.Wire.NoOpen.bind (LeanVM.Wire.noOpen_sampleN (P+4))
    fun _ => LeanVM.Wire.noOpen_verifyKeccak _ _ _
  have moves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) V :=
    Moves.seq' (Moves.sampleN (P+4)) fun inst _ => moves_verifyKeccak_le (B:=64) (by decide)
      (P+4) inst (reported (P+4) out inst)
  have only := allowed V ((LeanVM.Wire.noOpen_iff V).mp noOpen) moves
  have cost : VerifierProgram.CostLE 0 V (4*(P+4)+NativeQueryBudget.reductionCost 27) := by
    apply VerifierProgram.Costs.seq (VerifierProgram.Costs.sampleN (P+4)) _ (by omega)
    intro pt plen
    rw [show 4*(P+4)+NativeQueryBudget.reductionCost 27-4*(P+4) = NativeQueryBudget.reductionCost 27 by omega]
    exact NativeQueryBudget.verifyReduction (height:=0) _ _ _ (by omega)
  have cap : 4*(P+4)+NativeQueryBudget.reductionCost 27 ≤ 16384 :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 admitted) _).trans (by decide)
  have changeGame := phase V only _ cost cap s log fresh length (fun r _ => pay r) (fun _ _ => indE_le_one _)
  rw [ground] at changeGame
  have bridge := tape_bound S pay s.stream (used h) V only moves h le_rfl
  rw [Nat.sub_self,List.drop_zero] at bridge
  have estimate := wrong_digest_bound P col out path replay wrong (fromTape S s.stream (used h)) h
  have numeric : (25*((P+4:Nat):ℝ≥0∞)+938) / 2^128 ≤ 1513 / (2:ℝ≥0∞)^128 := by
    apply ENNReal.div_le_div_right
    exact_mod_cast (show 25*(P+4)+938 ≤ 1513 by omega)
  have pre : GrindFloor V 36 := by
    simpa only [V,VerifierProgram.bind_eq,Nat.zero_add] using floor_add (floor_zero (VerifierProgram.sampleChallenges (P+4)))
      (fun pt => keccak_floor (P+4) pt (reported (P+4) out pt))
  have floor := tree_floor pay V 36 pre s.stream none
  have portable := twelve_layer_bound (tree pay V s.stream none) floor
  apply portable.2 _ _ (bridge.trans (estimate.trans numeric))
  rwa [charged_eq]

/-- Transfer a history-uniform interactive bound for a scalar subprogram of
the native verifier. All phases consume the same fixed input tape and permutation
log; the entry conditions occur once, before the first instruction. -/
theorem of_interactive {A : Type} (V : VerifierProgram A)
    (moves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) V)
    (noOpen : LeanVM.Wire.NoOpen V)
    (n : Nat) (cost : VerifierProgram.CostLE 0 V n) (cap : n ≤ 16384)
    (floor : GrindFloor V 36) (pay : A → ℝ≥0∞) (unit : ∀ a, pay a ≤ 1)
    (error : ∀ (T : Strategy) (hist : List Ev),
      expect T V hist (fun a _ => pay a) ≤ 1513 / (2:ℝ≥0∞)^128)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128)
    (S : Strategy) (h : List Ev) :
    real (fun a _ => pay a) V s log ≤ (2:ℝ≥0∞)⁻¹ ^ 153 := by
  have only := allowed V ((LeanVM.Wire.noOpen_iff V).mp noOpen) moves
  have changeGame := phase V only n cost cap s log fresh length (fun a _ => pay a) (fun a _ => unit a)
  rw [ground] at changeGame
  have bridge := tape_bound S pay s.stream (used h) V only moves h le_rfl
  rw [Nat.sub_self,List.drop_zero] at bridge
  have portable := twelve_layer_bound (tree pay V s.stream none) (tree_floor pay V 36 floor s.stream none)
  apply portable.2 _ _ (bridge.trans (error _ _))
  rwa [charged_eq]


/-- Transfer an interactive error through a native fixed-tape run with a
specified total of mandatory grinding bits. The initial permutation log is
shared with the caller; the comparison term covers the entire scalar phase. -/
theorem scaled {A : Type} (V : VerifierProgram A)
    (moves : Moves (· ≤ 64) False (fun _ => True) (fun _ => False) V)
    (noOpen : LeanVM.Wire.NoOpen V) (n bits : Nat) (cost : VerifierProgram.CostLE 0 V n)
    (cap : n ≤ 16384) (floor : GrindFloor V bits) (pay : A → ℝ≥0∞) (unit : ∀ a, pay a ≤ 1)
    (bound : ℝ≥0∞) (error : ∀ (T : Strategy) (hist : List Ev), expect T V hist (fun a _ => pay a) ≤ bound)
    (s : VerifierProgramState) (log : Edges) (ground : s.sponge.ground = none)
    (fresh : ¬sharedCap log s.sponge.state) (length : log.length ≤ 2^128) (S : Strategy) (h : List Ev) :
    real (fun a _ => pay a) V s log ≤ (2:ℝ≥0∞)⁻¹^bits * bound + (2:ℝ≥0∞)⁻¹^433 := by
  have only := allowed V ((LeanVM.Wire.noOpen_iff V).mp noOpen) moves
  have live := phase V only n cost cap s log fresh length (fun a _ => pay a) (fun a _ => unit a)
  rw [ground,← charged_eq] at live
  have bridge := tape_bound S pay s.stream (used h) V only moves h le_rfl
  rw [Nat.sub_self,List.drop_zero] at bridge
  have charge := weighted (tree pay V s.stream none) bits (tree_floor pay V bits floor s.stream none)
  exact live.trans (add_le_add (charge.trans (mul_le_mul_of_nonneg_left (bridge.trans (error _ _)) zero_le)) le_rfl)

end AnnexC.GkrTransfer.Pow.Mirror
