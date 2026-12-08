import NativeGkrInteractive

namespace AnnexC.GkrTransfer
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Sound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.Interactive
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

/-- Scalar verifier code with native grinding, without Merkle operations. -/
def WithGrind {A : Type} : VerifierProgram A → Prop
  | .ret _ | .fail => True
  | .read k | .sample k => ∀ x, WithGrind (k x)
  | .grind b k => b ≤ 64 ∧ WithGrind k
  | .commit .. | .query .. => False

/-- One field challenge per fresh squeeze. A grind's successful draw keeps its
own field challenge for the next squeeze and uses the third lane for its guard. -/
noncomputable def idealPow {A : Type} (pay : A → List E → ℝ≥0∞) :
    VerifierProgram A → List E → Option E → ℝ≥0∞
  | .ret a, xs, _ => pay a xs
  | .read k, x::xs, none => idealPow pay (k x) xs none
  | .sample k, xs, none => avgE fun c => idealPow pay (k c) xs none
  | .sample k, xs, some c => idealPow pay (k c) xs none
  | .grind b k, _::xs, none => (2:ℝ≥0∞)⁻¹ ^ b * avgE fun c => idealPow pay k xs (some c)
  | _, _, _ => 0

private theorem discount_cap (b : Nat) : (2:ℝ≥0∞)⁻¹ ^ b ≤ 1 :=
  pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two)

theorem idealPow_cap {A : Type} (pay : A → List E → ℝ≥0∞) (unit : ∀ a xs, pay a xs ≤ 1)
    (p : VerifierProgram A) (xs : List E) (ground : Option E) : idealPow pay p xs ground ≤ 1 := by
  induction p generalizing xs ground with
  | ret a => exact unit a xs
  | fail | commit | query => exact zero_le_one
  | read k ih =>
    cases xs with
    | nil => exact zero_le_one
    | cons x xs => cases ground with
      | none => exact ih x xs none
      | some _ => exact zero_le_one
  | sample k ih => cases ground with
    | none => exact avgE_le_of_le fun c => ih c xs none
    | some c => exact ih c xs none
  | grind b k ih =>
    cases xs with
    | nil => exact zero_le_one
    | cons x xs => cases ground with
      | some _ => exact zero_le_one
      | none => exact (mul_le_mul' (discount_cap b) (avgE_le_of_le fun c => ih xs (some c))).trans_eq (one_mul 1)

/-- The native successful-nonce transition on a fresh input. Its proof-of-work discount
and field challenge come from one permutation answer. A collision is charged once. -/
theorem guarded_bound (log : Edges) (x : KeccakState) {H b : Nat} (δ K : ℝ≥0∞)
    (fresh : Common.forwardLookup log x = none) (size : log.length ≤ H)
    (room : H < population KeccakState) (small : correction KeccakState H ≤ 1+δ)
    (bits : b ≤ 64) (F : KeccakState → ℝ≥0∞) (g : E → ℝ≥0∞)
    (cap : ∀ u, F u ≤ 1) (unit : ∀ c, g c ≤ 1)
    (point : ∀ u, ¬sharedCap ((x,u)::log) u → F u ≤ g (challengeOf u)+K) :
    ∑ u, forwardMass log x u * (if powOk b (Keccak.lane u 2) then F u else 0) ≤
      (2:ℝ≥0∞)⁻¹^b * avgE g + K + (δ + repeatCharge H) := by
  let m := forwardMass log x
  let hit := fun u => Rom.ind (sharedCap ((x,u)::log) u)
  let ok := fun u => Rom.ind (powOk b (Keccak.lane u 2) = true)
  let ref := (2:ℝ≥0∞)⁻¹^b * avgE g
  have pt (u) : (if powOk b (Keccak.lane u 2) then F u else 0) ≤ (ok u*g (challengeOf u)+K)+hit u := by
    by_cases accept : powOk b (Keccak.lane u 2) = true
    · rw [ite_eq_left accept,show ok u = 1 from Rom.ind_of accept,one_mul]
      by_cases h : sharedCap ((x,u)::log) u
      · rw [show hit u = 1 from Rom.ind_of h]; exact (cap u).trans le_add_self
      · rw [show hit u = 0 from Rom.ind_of_not h,add_zero]; exact point u h
    · rw [ite_eq_right accept]; exact zero_le
  have one : ref ≤ 1 := (mul_le_mul' (discount_cap b) (avgE_le_of_le unit)).trans_eq (one_mul 1)
  have base := fresh_grind log x fresh size room bits g
  have good : correction KeccakState H*ref ≤ ref+δ := by
    calc
      _ ≤ (1+δ)*ref := by gcongr
      _ = ref+δ*ref := by rw [add_mul,one_mul]
      _ ≤ _ := add_le_add le_rfl ((mul_le_mul_of_nonneg_left one zero_le).trans_eq (mul_one δ))
  calc
    _ ≤ ∑ u, m u * ((ok u*g (challengeOf u)+K)+hit u) :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (pt u) zero_le
    _ = (∑ u, m u*(ok u*g (challengeOf u))) + K + ∑ u, m u*hit u := by
      simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,m,normalized,one_mul]
    _ ≤ (ref+δ)+K+repeatCharge H :=
      add_le_add (add_le_add (base.trans good) (le_refl K)) (fresh_cap log x fresh size room)
    _ = _ := by dsimp only [ref]; ac_rfl

def nonceSponge (s : Sponge) (nonce : E) : Sponge :=
  {s with pending:=s.pending++[(nonce,dsPowNonce)]}

def afterNonce (vs : VerifierProgramState) (u : KeccakState) (xs : List E) : VerifierProgramState :=
  {vs with sponge := ⟨u,[],some (challengeOf u)⟩,stream:=xs}

/-- The actual prover-supplied nonce can force a pending four-scalar block to be
flushed. In that case the native verifier makes two permutation calls. -/
theorem grind_run {A : Type} (b : Nat) (k : VerifierProgram A) (s : VerifierProgramState)
    (nonce : E) (xs : List E) (stream : s.stream = nonce::xs) (ground : s.sponge.ground = none) :
    let finish := fun (sp : Sponge) => do
      let u ← perm (duplexInput (nonceSponge sp nonce))
      if powOk b (Keccak.lane u 2) then Compile.run perm k (afterNonce s u xs) else pure none
    Compile.run perm (.grind b k) s =
      if s.sponge.pending.length = rateScalars then (perm (duplexInput s.sponge) >>= fun u => finish (clean u))
      else finish s.sponge := by
  dsimp only
  by_cases full : s.sponge.pending.length = rateScalars <;>
    simp [Compile.run,stream,ground,absorbNonce,Compile.absorb,duplex,full,clean,
      nonceSponge,afterNonce,bind_assoc]

end AnnexC.GkrTransfer
