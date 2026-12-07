import LeanVM.Protocol.EndToEnd.Sound.SkelDecode
import Mathlib.Tactic

/-! Exact metering of native scalar transcript operations at leanVM@d3228718.
Prior work: Keccak research PR #144 gives the successful-call formulas from
the Rust source and a Python trace. The definitions and proof below bind the
meter to the native Keccak program's returned histories, and separately to
the actual sponge's read, sample and nonce instructions. -/
namespace AnnexC.NativeDuplexCount
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash

structure Meter where
  pending : Nat
  saved : Bool
  calls : Nat
  words : Nat
  deriving DecidableEq

def mark (s : Sponge) (calls words : Nat) : Meter :=
  ⟨s.pending.length,s.ground.isSome,calls,words⟩

def observe (m : Meter) : Meter :=
  if m.pending = rateScalars then ⟨1,m.saved,m.calls+1,m.words+1⟩
  else ⟨m.pending+1,m.saved,m.calls,m.words+1⟩

def sample (m : Meter) : Meter :=
  if m.saved then {m with saved := false} else ⟨0,false,m.calls+1,m.words⟩

def nonce (m : Meter) : Meter :=
  let n := observe m
  ⟨0,true,n.calls+1,n.words⟩

def step (m : Meter) : Op → Option Meter
  | .read => if m.saved then none else some (observe m)
  | .sample => some (sample m)
  | .grind _ => if m.saved then none else some (nonce m)
  | .commit _ _ | .query => none

def counted (perm : KeccakState → KeccakState) (x : KeccakState) : StateM Nat KeccakState :=
  fun calls => (perm x,calls+1)

theorem observe_native (perm : KeccakState → KeccakState) (s : Sponge) (x : E) (tag c w : Nat)
    (fresh : s.ground = none) :
    let r := (absorb (counted perm) s x tag).run c
    step (mark s c w) .read = some (mark r.1 r.2 (w+1)) := by
  by_cases full : s.pending.length = rateScalars <;>
    simp [step,mark,observe,Compile.absorb,duplex,counted,StateT.run,bind,StateT.bind,pure,StateT.pure,full,fresh]

theorem sample_native (perm : KeccakState → KeccakState) (s : Sponge) (c w : Nat) :
    let r := (squeeze (counted perm) s).run c
    step (mark s c w) .sample = some (mark r.1.2 r.2 w) := by
  cases h : s.ground <;>
    simp [step,mark,sample,squeeze,duplex,counted,StateT.run,bind,StateT.bind,pure,StateT.pure,h]

theorem nonce_native (perm : KeccakState → KeccakState) (s : Sponge) (x : E) (bits c w : Nat)
    (fresh : s.ground = none) :
    let r := (absorbNonce (counted perm) s x).run c
    step (mark s c w) (.grind bits) = some (mark r.1.2 r.2 (w+1)) := by
  by_cases full : s.pending.length = rateScalars <;>
    simp [step,mark,nonce,observe,absorbNonce,Compile.absorb,duplex,counted,StateT.run,bind,StateT.bind,pure,StateT.pure,full,fresh]

end AnnexC.NativeDuplexCount
