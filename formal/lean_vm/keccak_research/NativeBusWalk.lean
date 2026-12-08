import NativeBusNonceLookup
namespace AnnexC.BusWalk
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor

def clean (u : KeccakState) : Sponge := ⟨u,[],none⟩

/-- Continue with both the coordinates and the exact state that follows them. -/
def trail {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) {A : Type} :
    Nat → KeccakState → (List E → KeccakState → m A) → m A
  | 0, u, k => k [] u
  | n+1, u, k => do
    let v ← π (nextInput u)
    trail π n v (fun zs w => k (challengeOf v :: zs) w)

theorem sample_cons {A : Type} (n : Nat) (k : List E → VerifierProgram A) :
    ((VerifierProgram.sampleChallenges (n+1)).bind k) =
      .sample (fun c => (VerifierProgram.sampleChallenges n).bind (fun cs => k (c::cs))) := by
  change (.sample (fun c => ((VerifierProgram.sampleChallenges n).bind
    (fun cs => .ret (c::cs))).bind k) : VerifierProgram A) = _
  simp only [VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

/-- Every sample is the native squeeze, including the final sponge passed to
the continuation, residual proof stream, opening list, and commitment roots. -/
theorem samples_run {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    {A : Type} (n : Nat) (vs : VerifierProgramState) (u : KeccakState)
    (k : List E → VerifierProgram A) :
    Compile.run π ((VerifierProgram.sampleChallenges n).bind k) {vs with sponge := clean u} =
    trail π n u (fun zs w => Compile.run π (k zs) {vs with sponge := clean w}) := by
  induction n generalizing u k with
  | zero => rfl
  | succ n ih =>
    rw [sample_cons]
    simp only [Compile.run,clean,native_tail_draw,bind_assoc,pure_bind,trail]
    exact congrArg (fun f => π (nextInput u) >>= f)
      (funext fun v => ih v (fun cs => k (challengeOf v :: cs)))

/-- The opening grind and first coordinate share a single native draw. The
following squeezes leave a clean sponge, with its real capacity, for the bus. -/
theorem opening_run {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    {A : Type} (n : Nat) (vs : VerifierProgramState) (u : KeccakState)
    (lo hi nonce : E) (rest : List E) (k : List E → VerifierProgram A) :
    Compile.run π ((prefixProgram (n+1)).bind k)
      {vs with sponge := rootSponge u lo hi, stream := nonce :: rest} =
    (do
      let v ← π (nonceInput u lo hi nonce)
      if powOk Whir.oodGrindingBits (Keccak.lane v 2) then
        trail π n v (fun zs w => Compile.run π (k (challengeOf v::zs)) {vs with sponge:=clean w,stream:=rest})
      else pure none) := by
  change Compile.run π (.grind Whir.oodGrindingBits ((VerifierProgram.sampleChallenges (n+1)).bind k)) _ = _
  rw [sample_cons]
  simp only [Compile.run,rootSponge,absorbNonce,Compile.absorb,duplex,rateScalars,
    List.length_cons,List.length_nil, Nat.reduceAdd, ite_eq_right (by decide : (2:Nat) ≠ 4),pure_bind,
    bind_assoc,nonceInput,squeeze]
  apply congrArg (fun f => π (nonceInput u lo hi nonce) >>= f)
  funext v
  split
  · exact samples_run π n {vs with stream:=rest} v (fun cs => k (challengeOf v::cs))
  · rfl

/-- Consume the OOD answer, a nonzero bus grind and its cached first weight,
using one real permutation query in the ongoing log. -/
theorem bus_run {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    {A : Type} (bits : Nat) (pos : bits ≠ 0) (vs : VerifierProgramState) (u : KeccakState)
    (y nonce : E) (rest : List E) (k : E → E → VerifierProgram A) :
    Compile.run π (VerifierProgram.readScalar.bind fun y =>
      (VerifierProgram.grindProofOfWork bits).bind fun _ =>
        VerifierProgram.sampleChallenge.bind (k y)) {vs with sponge:=clean u,stream:=y::nonce::rest} =
    (do
      let v ← π (busInput u y nonce)
      if powOk bits (Keccak.lane v 2) then
        Compile.run π (k y (challengeOf v)) {vs with sponge:=clean v,stream:=rest}
      else pure none) := by
  simp [VerifierProgram.readScalar,VerifierProgram.grindProofOfWork,pos,
    VerifierProgram.sampleChallenge,VerifierProgram.bind,Compile.run,clean,absorbNonce,
    Compile.absorb,duplex,rateScalars,squeeze,busInput,bind_assoc]

end AnnexC.BusWalk
