import NativeBusGrindFloor
namespace AnnexC.BusFloor
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier AnnexC.OodEntry AnnexC.FreshOod OracleComp OracleSpec

/-- After reading the OOD answer, the second pending scalar is the bus nonce. -/
def busInput (state : KeccakState) (answer nonce : E) :=
  duplexInput ⟨state,[(answer,dsObserve),(nonce,dsPowNonce)],none⟩

theorem bus_tag (s : KeccakState) (y b : E) : (busInput s y b)[7] = (4:UInt64) := by
  simp only [busInput, duplexInput, Vector.getElem_ofFn]
  rfl

theorem header_tag7 (s : KeccakState) (a : Four) : (headerInput s a)[7] = (1:UInt64) := by
  simp only [headerInput, duplexInput, Vector.getElem_ofFn]
  rfl

theorem ood_nonce_tag7 (s : KeccakState) (lo hi nonce : E) :
    (nonceInput s lo hi nonce)[7] = (1:UInt64) := by
  simp only [nonceInput, duplexInput, Vector.getElem_ofFn]
  rfl

theorem squeeze_tag7 (s : KeccakState) : (nextInput s)[7] = (0:UInt64) := by
  simp only [nextInput,duplexInput,Vector.getElem_ofFn]
  rfl

private theorem disjoint7 {x t : KeccakState} (first : x[7] ≠ (4:UInt64))
    (second : t[7] = (4:UInt64)) : x ≠ t :=
  fun eq => first (eq ▸ second)

/-- The OOD nonce and all following coordinate queries leave every bus-nonce
lookup unchanged, also when the OOD draws themselves repeat. -/
theorem ood_log (n : Nat) (x t : KeccakState) (first : x ≠ t) (tag : t[7] = (4:UInt64))
    (log : Edges) (p : (KeccakState × List E) × Edges)
    (reachable : p ∈ support ((block n x).run log)) :
    Common.forwardLookup p.2 t = Common.forwardLookup log t := by
  induction n generalizing x log p with
  | zero =>
    simp only [block,StateT.run_bind,StateT.run_pure,mem_support_bind_iff] at reachable
    obtain ⟨u,hu,hp⟩ := reachable
    obtain rfl := OracleComp.eq_of_mem_support_pure _ hp
    exact (forward_log log x u hu).2 t first
  | succ n ih =>
    simp only [block,StateT.run_bind,StateT.run_pure,mem_support_bind_iff] at reachable
    obtain ⟨u,hu,v,hv,hp⟩ := reachable
    obtain rfl := OracleComp.eq_of_mem_support_pure _ hp
    exact (ih (nextInput u.1) (disjoint7 (by rw [squeeze_tag7]; decide) tag) u.2 v hv).trans
      ((forward_log log x u hu).2 t first)

theorem header_keeps_bus (log : Edges) (seed : KeccakState) (a b : Four)
    (p : KeccakState × Edges) (seen : p ∈ support ((headerDraws seed a b).run log))
    (t : KeccakState) (tag : t[7] = (4:UInt64)) :
    Common.forwardLookup p.2 t = Common.forwardLookup log t := by
  simp only [headerDraws,StateT.run_bind,mem_support_bind_iff] at seen
  obtain ⟨u,hu,hp⟩ := seen
  have one := (forward_log log (headerInput seed a) u hu).2 t
    (disjoint7 (by rw [header_tag7]; decide) tag)
  have two := (forward_log u.2 (headerInput u.1 b) p hp).2 t
    (disjoint7 (by rw [header_tag7]; decide) tag)
  exact two.trans one

/-- This starts immediately after the IV seed permutation. Its input, and any
earlier prover queries, may already occur in that log. Both are retained. -/
theorem before_bus (log : Edges) (seed : KeccakState) (a b : Four)
    (p : KeccakState × Edges) (header : p ∈ support ((headerDraws seed a b).run log))
    (lo hi nonce : E) (n : Nat) (q : (KeccakState × List E) × Edges)
    (coords : q ∈ support ((block n (nonceInput p.1 lo hi nonce)).run p.2))
    (state : KeccakState) (answer busNonce : E) :
    Common.forwardLookup q.2 (busInput state answer busNonce) =
      Common.forwardLookup log (busInput state answer busNonce) := by
  let t := busInput state answer busNonce
  have tag : t[7] = (4:UInt64) := bus_tag .. 
  exact (ood_log n _ t (disjoint7 (by rw [ood_nonce_tag7]; decide) tag) tag p.2 q coords).trans
    (header_keeps_bus log seed a b p header t tag)

end AnnexC.BusFloor
