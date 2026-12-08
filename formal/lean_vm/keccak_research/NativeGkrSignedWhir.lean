import NativeGkrWhirClaims
import VerifierSubstitution

namespace AnnexC.GkrTransfer.Pow.SignedWhir
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.KeccakGkr LeanVM.Wire
open AnnexC.TablePoint AnnexC.Native AnnexC.Interactive AnnexC.VerifierBound
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- Use the 128 signed KoalaBear quintic wires per native scalar in the
Annex C arithmetic. The public input, permutation and stack-opening verifier
are the ones in the pin. Retain the actual claims submitted to WHIR. -/
noncomputable def afterRoot (lr : Layout × Nat) (input : Digest256) : VerifierProgram (List Verifier.StackClaim) := do
  let layout := lr.1
  let ood ← readOod layout.stackLog
  let bus ← verifyBusBalance computedBytecodeValue layout
  let evs ← tablePhase layout bus
  let pub ← publicInputPhase layout input
  let r ← Substitution.phase layout evs
  let tw ← ringSwitch r.2.1 r.2.2
  let batch := WhirOpening.claims layout (bus.claims ++ tableColumnClaims evs ++ pub) ood r tw
  verifyStackedOpening layout.stackLog lr.2 batch
  return batch

/-- The two ASTs return the same whole WHIR batch, including weights, points
and targets. They also take exactly the same rejecting branches. -/
theorem same_claims (lr : Layout × Nat) (input : Digest256) :
    afterRoot lr input = WhirClaims.afterRoot lr input := by
  simp only [afterRoot,WhirClaims.afterRoot,WhirClaims.capture,WhirClaims.claims,RingPrefix.ring,
    Substitution.phase_eq,VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

theorem selected_after_header (P : Nat) (admitted : P+4 ≤ 23) (prog : LeanIsaProgram) (sz : Sizes)
    (ht : sz.τ 5 = P+4) (rate : Nat) (adm : Whir.Admissible (verifierLayout prog sz).stackLog rate)
    (input : Digest256) (a b : Four) (lo hi : E) (shape : Nat × Nat)
    (hl : LayoutBounds (verifierLayout prog sz)) (hh : (verifierLayout prog sz).tableLogHeights[opKeccak]? = some (P+4))
    (low : (verifierLayout prog sz).stackLog ≠ 0) (height : (verifierLayout prog sz).stackLog ≤ Whir.maxLogStack)
    (choose : KeccakState × Edges → Word) (tape : KeccakState × Edges → List E)
    (paths : KeccakState × Edges → List (List Opening)) (S : Strategy) (h : List Ev) :
    let layout := verifierLayout prog sz
    mean ((WordHistory.drawHeader prog input a b).run []) (fun p =>
      let C := LeanVM.Protocol.EndToEnd.Candidates layout.stackLog rate (Whir.Params.thr0Of layout.stackLog rate) (choose p)
      let s : VerifierProgramState := ⟨rootSponge p.1 lo hi,tape p,paths p,[(digestFromHalves (lo,hi),shape)]⟩
      mean ((Compile.run perm (afterRoot (layout,rate) input) s).run p.2) (RingBinding.ended fun cs =>
        ∃ q ∈ C, RingOpening.allHold q cs ∧ DerivedDigest.wrongReplay prog sz q)) ≤ (2:ℝ≥0∞)⁻¹^159 := by
  simp only [same_claims]
  exact WhirClaims.selected_after_header P admitted prog sz ht rate adm input a b lo hi shape hl hh low height choose tape paths S h

/-- Direct comparison for every fixed remaining proof and valid header with
the signed full verifier and the native verifier in the same oracle monad. -/
theorem signed_at_header (prog : LeanIsaProgram) (publicInput : PublicInput) (a b : Four) (lo hi : E)
    (tail : List E) (os : List (List Opening)) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf (bytecodeWords prog) (a.words++b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape) :
    let input := publicInputDigest publicInput
    let proof : Proof := ⟨a.words++b.words++lo::hi::tail,os⟩
    Substitution.fullVerifier perm prog publicInput proof = verifyWith perm (bytecodeWords prog) input proof ∧
    Substitution.fullVerifier perm prog publicInput proof =
      (do let v ← WordHistory.drawHeader prog input a b
          let r ← Compile.run perm (afterRoot lr input)
            ⟨rootSponge v lo hi,tail,os,[(digestFromHalves (lo,hi),shape)]⟩
          match r with
          | none => pure false
          | some (_,last) => pure (last.stream.isEmpty && last.openings.isEmpty)) := by
  dsimp only
  rw [Substitution.fullVerifier_eq,same_claims]
  exact ⟨rfl,WhirClaims.native_at_header prog _ a b lo hi tail os lr shape sizes valid⟩

end AnnexC.GkrTransfer.Pow.SignedWhir
