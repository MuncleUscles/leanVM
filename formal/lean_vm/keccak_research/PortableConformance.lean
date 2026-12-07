import PortableVerifier
import LeanVM.Protocol.Compile.Prog
import Statement.Verifier.Keccak

namespace AnnexC.PortableConformance

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

def primitives : AnnexCTranscript.Ops VerifierProgram E :=
  ⟨VerifierProgram.readScalar, VerifierProgram.sampleChallenge, VerifierProgram.grindProofOfWork,
   fun a b => VerifierProgram.require (a = b)⟩

private theorem reads (n : Nat) : AnnexCTranscript.readScalars primitives n = VerifierProgram.readScalars n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AnnexCTranscript.readScalars,VerifierProgram.readScalars,ih]; rfl

private theorem coins (n : Nat) : AnnexCTranscript.sampleChallenges primitives n = VerifierProgram.sampleChallenges n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AnnexCTranscript.sampleChallenges,VerifierProgram.sampleChallenges,ih]; rfl

private theorem round (n : Nat) (v : E) (eq : Option E) :
    AnnexCTranscript.sumcheckRoundPoly primitives n v eq = LeanVM.Protocol.Verifier.sumcheckRoundPoly n v eq := by
  cases eq <;> simp only [AnnexCTranscript.sumcheckRoundPoly,LeanVM.Protocol.Verifier.sumcheckRoundPoly,reads] <;> rfl

private theorem sumcheck (n : Nat) (v : E) (eqs : List (Option E)) :
    AnnexCTranscript.sumcheck primitives v n eqs = LeanVM.Protocol.Verifier.sumcheck v n eqs := by
  induction eqs generalizing v with
  | nil => rfl
  | cons eq es ih =>
    simp only [AnnexCTranscript.sumcheck,LeanVM.Protocol.Verifier.sumcheck,round,ih]
    rfl

def nativeClaim (c : AnnexCTranscript.KeccakClaim E) : LeanVM.Protocol.Verifier.KeccakClaim := ⟨c.value,c.mu,c.point,c.weights⟩
def portableClaim (c : LeanVM.Protocol.Verifier.KeccakClaim) : AnnexCTranscript.KeccakClaim E := ⟨c.value,c.mu,c.point,c.weights⟩

private theorem layer {T : Type} (h step : Nat) (c : AnnexCTranscript.KeccakClaim E)
    (k : AnnexCTranscript.KeccakClaim E → VerifierProgram T) :
    (AnnexCTranscript.verifyKeccakLayer primitives h step c).bind k =
      (LeanVM.Protocol.Verifier.verifyKeccakLayer h step (nativeClaim c)).bind (fun d => k (portableClaim d)) := by
  simp only [AnnexCTranscript.verifyKeccakLayer,LeanVM.Protocol.Verifier.verifyKeccakLayer,reads,sumcheck,VerifierProgram.bind_eq,
    VerifierProgram.pure_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
  rfl

private theorem layers {T : Type} (h : Nat) (ss : List Nat) (c : AnnexCTranscript.KeccakClaim E)
    (k : AnnexCTranscript.KeccakClaim E → VerifierProgram T) :
    (AnnexCTranscript.keccakLayers primitives h ss c).bind k =
      (LeanVM.Protocol.Verifier.keccakLayers h ss (nativeClaim c)).bind (fun d => k (portableClaim d)) := by
  induction ss generalizing c with
  | nil => rfl
  | cons step ss ih =>
    simp only [AnnexCTranscript.keccakLayers,LeanVM.Protocol.Verifier.keccakLayers,VerifierProgram.bind_eq,VerifierProgram.bind_assoc]
    rw [layer]
    exact congrArg (LeanVM.Protocol.Verifier.verifyKeccakLayer h step (nativeClaim c)).bind
      (funext fun d => ih (portableClaim d))

private theorem opening (h : Nat) (c : AnnexCTranscript.KeccakClaim E) (start count : Nat) (v : E) :
    AnnexCTranscript.keccakOpen primitives h c start count v = LeanVM.Protocol.Verifier.keccakOpen h (nativeClaim c) start count v := by
  simp only [AnnexCTranscript.keccakOpen,LeanVM.Protocol.Verifier.keccakOpen,sumcheck]
  rfl

private theorem kernels (point : List E) : AnnexCTranscript.eqKernel point = LeanVM.Protocol.Verifier.eqKernel point := rfl
private theorem dots (xs ys : List E) : AnnexCTranscript.dot xs ys = LeanVM.Protocol.Verifier.dot xs ys := rfl
private theorem segments : AnnexCTranscript.keccakSegments = LeanVM.Protocol.Verifier.keccakSegments := rfl
private theorem bits : AnnexCTranscript.keccakBits = LeanVM.Protocol.Verifier.keccakBits := rfl
private theorem depth : AnnexCTranscript.keccakDepth = LeanVM.Protocol.Verifier.keccakDepth := rfl
private theorem segmentBits : AnnexCTranscript.keccakSegmentBits = LeanVM.Protocol.Verifier.keccakSegmentBits := rfl
private theorem laneBits : AnnexCTranscript.keccakLaneBits = LeanVM.Protocol.Verifier.keccakLaneBits := rfl
private theorem columnId : AnnexCTranscript.qkeccak = LeanVM.Protocol.Verifier.qkeccak := rfl
private theorem wordBits : AnnexCTranscript.kBits = LeanVM.Protocol.Verifier.kBits := rfl
private theorem grinding (n : Nat) : AnnexCTranscript.grindingBits n = grindingBits n := rfl

private theorem first (inst seg lanes ys : List E) (v : E) :
    nativeClaim (AnnexCTranscript.keccakFirstClaim LeanVM.Protocol.Verifier.eOfNat inst seg lanes ys v) =
      LeanVM.Protocol.Verifier.keccakFirstClaim inst seg lanes ys v := by
  simp only [AnnexCTranscript.keccakFirstClaim,LeanVM.Protocol.Verifier.keccakFirstClaim,nativeClaim,kernels,dots,segments,bits]

private theorem back (c : LeanVM.Protocol.Verifier.KeccakClaim) : nativeClaim (portableClaim c) = c := rfl

private theorem foldPairs_eq (r : E) : ∀ xs : List E,
    AnnexCTranscript.foldPairs r xs = LeanVM.Protocol.Verifier.foldPairs r xs
  | [] => rfl
  | [_] => rfl
  | a :: b :: xs => by
    simp only [AnnexCTranscript.foldPairs,LeanVM.Protocol.Verifier.foldPairs,foldPairs_eq r xs]

private theorem multilinear (xs point : List E) :
    AnnexCTranscript.multilinearEval xs point = LeanVM.Protocol.Verifier.multilinearEval xs point := by
  simp only [AnnexCTranscript.multilinearEval,LeanVM.Protocol.Verifier.multilinearEval,foldPairs_eq]

/-- At the pinned native types and instructions, the whole portable program
equals the upstream verifier on every height, point and list of output values. -/
theorem verifier_eq (h : Nat) (inst ys : List E) :
    AnnexCTranscript.verifyKeccak LeanVM.Protocol.Verifier.ColumnClaim.mk LeanVM.Protocol.Verifier.eOfNat primitives h inst ys = LeanVM.Protocol.Verifier.verifyKeccak h inst ys := by
  have two : 1 < AnnexCTranscript.keccakSegments := by decide
  have twoNative : 1 < LeanVM.Protocol.Verifier.keccakSegments := by decide
  simp only [AnnexCTranscript.verifyKeccak,AnnexCTranscript.outputOpening,LeanVM.Protocol.Verifier.verifyKeccak,
    ite_eq_left two,ite_eq_left twoNative,coins,reads,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
  simp only [layers,opening,sumcheck]
  simp only [first,back,multilinear,dots,depth,segments,segmentBits,laneBits,wordBits,columnId,grinding]
  simp only [primitives,portableClaim]

-- The native datatype has exactly the seven constructors of the portable
-- transcript language. This map preserves each effect and its continuation.
def toPortable {α : Type} : VerifierProgram α → AnnexCTranscript.Program E K α
  | .ret a => .ret a
  | .fail => .fail
  | .read k => .read (fun e => toPortable (k e))
  | .sample k => .sample (fun e => toPortable (k e))
  | .grind n k => .grind n (toPortable k)
  | .commit h w k => .commit h w (toPortable k)
  | .query i ps k => .query i ps (fun rows => toPortable (k rows))

private theorem mapBind {α β : Type} (p : VerifierProgram α) (k : α → VerifierProgram β) :
    toPortable (p.bind k) = (toPortable p).bind (fun a => toPortable (k a)) := by
  induction p with
  | ret | fail => rfl
  | read f ih | sample f ih | query _ _ f ih => simp only [VerifierProgram.bind,toPortable,AnnexCTranscript.Program.bind,ih]
  | grind _ p ih | commit _ _ p ih => simp only [VerifierProgram.bind,toPortable,AnnexCTranscript.Program.bind,ih]

private theorem readProgram (n : Nat) :
    toPortable (VerifierProgram.readScalars n) = AnnexCTranscript.readScalars (AnnexCTranscript.instructions E K) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [VerifierProgram.readScalars,AnnexCTranscript.readScalars,VerifierProgram.bind_eq,
      VerifierProgram.pure_eq,mapBind,ih,AnnexCTranscript.Program.bind_eq]
    rfl

/-- The subprogram at Statement/Verifier/Keccak.lean:212-214, before the pure
record assembly. The scalar multiplier is the native multilinear evaluation
and the folded weights are the output of the native slot sumcheck. -/
def nativeSlices (scale : E) (weights : List E) (value : E) : VerifierProgram (List E) := do
  let slices ← VerifierProgram.readScalars LeanVM.Protocol.Verifier.kBits
  VerifierProgram.require (scale * LeanVM.Protocol.Verifier.dot weights slices = value)
  return slices

private theorem terminal_eq (scale : E) (weights : List E) (value : E) :
    toPortable (nativeSlices scale weights value) = AnnexCTranscript.terminalOpening (K := K) scale weights value := by
  simp only [nativeSlices,AnnexCTranscript.terminalOpening,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    mapBind,readProgram,AnnexCTranscript.Program.bind_eq,wordBits,dots]
  apply congrArg (AnnexCTranscript.readScalars (AnnexCTranscript.instructions E K) LeanVM.Protocol.Verifier.kBits).bind
  funext xs
  simp only [VerifierProgram.require,AnnexCTranscript.instructions]
  split <;> rfl

/-- Exact agreement between the native terminal subprogram and the scored
decoder. Every non-read native event is excluded, and the untouched continuation
may be any list of subsequent messages. -/
theorem native_terminal_replay (scale : E) (weights : List E) (value : E)
    (events : List (AnnexCTranscript.Event E K)) (xs : List E) (rest : List (Option E)) :
    AnnexCTranscript.Path (toPortable (nativeSlices scale weights value)) events xs ↔
      events = xs.map AnnexCTranscript.Event.read ∧
      AnnexCTranscript.decodeOpening scale weights value (xs.map some ++ rest) = some (xs,rest) := by
  rw [terminal_eq,AnnexCTranscript.terminal_iff,AnnexCTranscript.decode_opening_iff]
  tauto

end AnnexC.PortableConformance
