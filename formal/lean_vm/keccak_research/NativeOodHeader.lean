import NativeOodInterpreter

namespace AnnexC.OodEntry

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash
open AnnexC.FreshOod OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- Four scalars, the pinned transcript's full absorb buffer. -/
structure Four where
  first : E
  second : E
  third : E
  fourth : E

def Four.words (g : Four) : List E := [g.first,g.second,g.third,g.fourth]

def headerInput (state : KeccakState) (g : Four) : KeccakState :=
  duplexInput ⟨state,g.words.map (fun v => (v,dsObserve)),none⟩

def rootSponge (state : KeccakState) (lo hi : E) : Sponge :=
  ⟨state,[(lo,dsObserve),(hi,dsObserve)],none⟩

def nonceInput (state : KeccakState) (lo hi nonce : E) : KeccakState :=
  duplexInput ⟨state,[(lo,dsObserve),(hi,dsObserve),(nonce,dsPowNonce)],none⟩

theorem header_tag (state : KeccakState) (g : Four) :
    (headerInput state g)[11] = (1 : UInt64) := by
  simp only [headerInput,duplexInput,Vector.getElem_ofFn]
  rfl

theorem nonce_tag (state : KeccakState) (lo hi nonce : E) :
    (nonceInput state lo hi nonce)[11] = (4 : UInt64) := by
  simp only [nonceInput,duplexInput,Vector.getElem_ofFn]
  rfl

theorem seed_tag (iv d : Digest256) : (seedInput iv d)[11] = (0 : UInt64) := by
  simp only [seedInput,Vector.getElem_ofFn]
  rfl

/-- The two size-header flushes perform exactly two real permutation calls on
every accepted announcement. The continuation sees the real root and stream. -/
theorem run_header {m : Type → Type} [Monad m] [LawfulMonad m] (π : KeccakState → m KeccakState)
    {A : Type} (code : List K) (a b : Four) (lr : Layout × Nat) (shape : Nat × Nat)
    (sizes : sizesOf code (a.words ++ b.words) = some lr)
    (valid : commitShapeOf lr.1.stackLog lr.2 = some shape)
    (seed : KeccakState) (lo hi : E) (rest : List E) (os : List (List Opening))
    (f : Layout × Nat → VerifierProgram A) :
    Compile.run π ((readAnnouncedSizes code).bind fun l =>
      (commitStack l.1.stackLog l.2).bind fun _ => f l)
      ⟨⟨seed,[],none⟩,a.words ++ b.words ++ lo :: hi :: rest,os,[]⟩ =
    (do
      let u ← π (headerInput seed a)
      let v ← π (headerInput u b)
      Compile.run π (f lr) ⟨rootSponge v lo hi,rest,os,[(digestFromHalves (lo,hi),shape)]⟩) := by
  have eight : 2 + tables.length = 8 := rfl
  rw [readAnnouncedSizes_eq]
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,eight]
  cases a; cases b
  simp only [Four.words,List.cons_append,List.nil_append] at sizes ⊢
  simp [VerifierProgram.readScalars,VerifierProgram.readScalar,VerifierProgram.bind_eq,
    VerifierProgram.pure_eq,VerifierProgram.bind,Compile.run,Compile.absorb,duplex,rateScalars,
    sizes,commitStack_eq,valid,Verifier.liftOption,VerifierProgram.readCommitment,
    headerInput,Four.words,rootSponge,List.map]

/-- The lazy forward oracle changes at most its queried input.  This holds
pointwise, including for a cached query and an arbitrary supplied log. -/
theorem forward_log {W : Type} [DecidableEq W] [Fintype W] [SampleableType W]
    (log : Common.PermutationEdges W) (x : W) (p : W × Common.PermutationEdges W)
    (seen : p ∈ support ((Common.lazyRandomPermutation (.forward x)).run log)) :
    p.2.length ≤ log.length+1 ∧ ∀ t : W, x ≠ t →
      Common.forwardLookup p.2 t = Common.forwardLookup log t := by
  change p ∈ support (match Common.forwardLookup log x with
    | some u => pure (u, log)
    | none => (fun u => (u,(x,u)::log)) <$> Common.uniformAvoiding (log.map Prod.snd)) at seen
  cases cached : Common.forwardLookup log x with
  | some u =>
    rw [cached] at seen
    obtain rfl := OracleComp.eq_of_mem_support_pure _ seen
    exact ⟨by simp,fun _ _ => rfl⟩
  | none =>
    rw [cached] at seen
    obtain ⟨u,_,rfl⟩ := OracleComp.mem_support_map_peel
      (fun u => (u,(x,u)::log)) (Common.uniformAvoiding (log.map Prod.snd)) seen
    exact ⟨by simp,fun t ne => by simp [Common.forwardLookup,ne]⟩

theorem other_query (log : Edges) (x : KeccakState) (tag : x[11] ≠ (4 : UInt64))
    (p : KeccakState × Edges) (seen : p ∈ support ((perm x).run log)) :
    p.2.length ≤ log.length+1 ∧ ∀ t : KeccakState, t[11] = (4 : UInt64) →
      Common.forwardLookup p.2 t = Common.forwardLookup log t := by
  obtain ⟨len,keep⟩ := forward_log log x p seen
  exact ⟨len,fun t ht => keep t (fun eq => tag (eq ▸ ht))⟩

noncomputable def headerDraws (seed : KeccakState) (a b : Four) : M KeccakState := do
  let u ← perm (headerInput seed a)
  perm (headerInput u b)

/-- Pointwise over all outputs of the two actual prefix queries. Every nonce
lookup is exactly the one in the entry log; the prefix adds at most two edges. -/
theorem header_log (log : Edges) (seed : KeccakState) (a b : Four)
    (p : KeccakState × Edges) (seen : p ∈ support ((headerDraws seed a b).run log)) :
    p.2.length ≤ log.length+2 ∧ ∀ t : KeccakState, t[11] = (4 : UInt64) →
      Common.forwardLookup p.2 t = Common.forwardLookup log t := by
  simp only [headerDraws,StateT.run_bind,mem_support_bind_iff] at seen
  obtain ⟨u,hu,hp⟩ := seen
  have one := other_query log (headerInput seed a) (by rw [header_tag]; decide) u hu
  have two := other_query u.2 (headerInput u.1 b) (by rw [header_tag]; decide) p hp
  exact ⟨by omega,fun t ht => (two.2 t ht).trans (one.2 t ht)⟩

/-- When the nonce input had no answer before the header, the exception in
the fixed-nonce theorem vanishes. The condition quantifies over the actual
capacity carried into the root and allows an arbitrary initial oracle log. -/
theorem entry_after_header (log : Edges) (seed : KeccakState) (a b : Four)
    (p : KeccakState × Edges) (seen : p ∈ support ((headerDraws seed a b).run log))
    (lo hi nonce : E) (n H : Nat) (room : log.length+2+n ≤ H)
    (fresh : Common.forwardLookup log (nonceInput p.1 lo hi nonce) = none) :
    entryException (rootSponge p.1 lo hi) nonce n H p.2 = 0 := by
  obtain ⟨size,lookup⟩ := header_log log seed a b p seen
  apply entry_zero _ _ _ _ _ (by change 2 ≠ 4; decide)
  · exact (lookup _ (nonce_tag ..)).trans fresh
  · omega

/-- The first permutation call of the seeded verifier also preserves these
lookups. Hashing the bytecode to obtain the IV is a separate earlier stage. -/
noncomputable def seededHeader (iv d : Digest256) (a b : Four) : M KeccakState := do
  let seed ← perm (seedInput iv d)
  headerDraws seed a b

theorem seeded_log (log : Edges) (iv d : Digest256) (a b : Four)
    (p : KeccakState × Edges) (seen : p ∈ support ((seededHeader iv d a b).run log)) :
    p.2.length ≤ log.length+3 ∧ ∀ t : KeccakState, t[11] = (4 : UInt64) →
      Common.forwardLookup p.2 t = Common.forwardLookup log t := by
  simp only [seededHeader,StateT.run_bind,mem_support_bind_iff] at seen
  obtain ⟨u,hu,hp⟩ := seen
  have one := other_query log _ (by rw [seed_tag]; decide) u hu
  obtain ⟨sz,eq⟩ := header_log u.2 u.1 a b p hp
  exact ⟨by omega,fun t ht => (eq t ht).trans (one.2 t ht)⟩

end AnnexC.OodEntry
