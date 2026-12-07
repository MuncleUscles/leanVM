import SharpExecution
import LeanVM.Guest.Ref.Keccak

/-! Guest hash calls on the pinned Annex C table, leanVM d3228718.
The cell wiring follows crates/zkdsl_compiler/src/lower/builtins.rs:275–340.
Neither the wiring relation nor the continuation history evaluates Keccak-f. -/
namespace AnnexC.GuestHashRows

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value.Keccak
open AnnexC.VerifierBound AnnexC.OpeningReduction
open scoped ENNReal

variable {ι X : Type}

/-- Cells available before block zero and after each indicated candidate row.
The last block of a call writes the even layout, also used by a continuation. -/
def states (row : Nat → Trace.Row) (initial : Fin 13 → E) (blocks : Nat) : Nat → Fin 13 → E
  | 0 => initial
  | k+1 => cellsOfState (row k).2 (outLayout blocks k)

/-- Nine rate cells take the padded message, and the four capacity cells
carry over. The address and both layouts are the pinned guest definitions. -/
def linked (row : Nat → Trace.Row) (initial : Fin 13 → E) (padded : List E) (blocks : Nat) : Prop :=
  ∀ k < blocks, stateOfCells (blockIn padded k (states row initial blocks k)) (inLayout k) = (row k).1

private theorem cells_relation {row : Nat → Trace.Row} {initial : Fin 13 → E}
    {padded : List E} {blocks : Nat} (valid : ∀ k, Trace.Valid (row k))
    (ports : linked row initial padded blocks) (k : Nat) (hk : k < blocks) :
    KeccakCellsRelation (blockIn padded k (states row initial blocks k)) (inLayout k)
      (states row initial blocks (k+1)) (outLayout blocks k) .all := by
  intro c _
  change cellsOfState (row k).2 (outLayout blocks k) c = _
  rw [ports k hk, valid k]

/-- Every saved state is built from earlier whole-block calls on the same
candidate, starting from the actual zero state. -/
inductive Prefix (rows : ι → Trace.Row) : List UInt8 → (Fin 13 → E) → Prop where
  | start : Prefix rows [] (cellsOfState zeroState false)
  | whole {pre start} (previous : Prefix rows pre start) (cells : List E) (blocks : Nat)
      (select : Nat → ι) (size : 16*cells.length = rate*blocks)
      (ports : linked (rows ∘ select) start cells blocks) :
      Prefix rows (pre ++ cellsBytes cells) (states (rows ∘ select) start blocks blocks)

/-- The cells carried between calls represent precisely the bytes consumed so far. -/
theorem prefix_state {rows : ι → Trace.Row} (valid : ∀ i, Trace.Valid (rows i))
    {pre start} (hist : Prefix rows pre start) :
    ∃ n, pre.length = rate*n ∧ start = cellsOfState (absorbChunks n zeroState pre) false := by
  induction hist with
  | start => exact ⟨0, by simp, rfl⟩
  | whole prev cells B select size ports ih =>
    obtain ⟨n,hpre,hstart⟩ := ih
    obtain ⟨state,len⟩ := keccak_whole hpre size hstart
      (I := fun k => blockIn cells k (states _ _ B k))
      (O := states _ _ B)
      (fun k _ c hc => by simp [blockIn,hc])
      (fun k _ c hc => by simp [blockIn, Nat.not_lt_of_ge hc])
      (cells_relation (fun k => valid (select k)) ports)
    exact ⟨n+B,len,state⟩

/-- Keccak's two digest cells after an arbitrary continuation and a final
byte-length call, including an empty suffix and coincident padding markers. -/
theorem final_digest {rows : ι → Trace.Row} (valid : ∀ i, Trace.Valid (rows i))
    {pre start} (hist : Prefix rows pre start) (cells : List E) (len : Nat)
    (hlen : len ≤ 16*cells.length) (zeros : ∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0)
    (select : Nat → ι) (ports : linked (rows ∘ select) start (padCells cells len) (len/rate+1)) :
    let O := states (rows ∘ select) start (len/rate+1) (len/rate+1)
    (O 0,O 1) = digestHalves (keccak256 (pre ++ (cellsBytes cells).take len)) := by
  obtain ⟨n,hpre,hstart⟩ := prefix_state valid hist
  apply keccak_final_digest hpre hlen zeros hstart
    (I := fun k => blockIn (padCells cells len) k (states (rows ∘ select) start (len/rate+1) k))
  · intro k _ c hc
    simp [blockIn,hc]
  · intro k _ c hc
    simp [blockIn,Nat.not_lt_of_ge hc]
  · exact cells_relation (fun k => valid (select k)) ports

/-- Match the inputs and only the outputs the instruction writes. This
uses the real reference-language command, with the input and output layouts
chosen by the guest and the 25 output lanes from a single candidate row. -/
def matched (rows : ι → Trace.Row) (ρ : X → E) : Cmd X → Prop
  | .keccak ins outs inOdd outOdd =>
      ins.length = 13 ∧ ∃ (i : ι) (oc : KeccakOutputCells), outs.length = oc.cellCount ∧
        stateOfCells (cells13 (ins.map (Tm.eval ρ))) inOdd = (rows i).1 ∧
        ∀ c : Fin 13, c.val < oc.cellCount →
          cells13 (outs.map (Tm.eval ρ)) c = cellsOfState (rows i).2 outOdd c
  | _ => False

private theorem commands_hold {rows : ι → Trace.Row} (valid : ∀ i, Trace.Valid (rows i))
    (rd : Reader) (ρ : X → E) (cmds : List (Cmd X)) (ports : ∀ cmd ∈ cmds, matched rows ρ cmd) :
    Cmd.SatList rd ρ cmds := by
  induction cmds with
  | nil => trivial
  | cons cmd rest ih =>
    refine ⟨?_,ih (fun c h => ports c (List.mem_cons_of_mem _ h))⟩
    have link := ports cmd List.mem_cons_self
    cases cmd <;> try exact False.elim link
    obtain ⟨width,i,oc,arity,hin,hout⟩ := link
    refine ⟨by simpa using width,oc,by simpa using arity,?_⟩
    intro c hc
    rw [hin,← valid i]
    exact hout c hc

/-- The actual guest command list also handles a one-cell truncated digest. -/
theorem command_digest {rows : ι → Trace.Row} (valid : ∀ i, Trace.Valid (rows i)) (ρ : X → E)
    (st : Nat → Nat → Tm X) (msg out : List (Tm X)) (width : out.length = 1 ∨ out.length = 2)
    (ports : ∀ cmd ∈ sponge st msg msg.length out, matched rows ρ cmd) :
    out.map (Tm.eval ρ) =
      let d := digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))
      [d.1,d.2].take out.length :=
  ((satList_sponge (rd:=fun _ => none) st msg rfl out width).mp
    (commands_hold valid _ ρ _ ports)).2

def wrongFinal (rows : ι → Trace.Row) : Prop :=
  ∃ pre start, Prefix rows pre start ∧ ∃ (cells : List E) (len : Nat) (select : Nat → ι),
    len ≤ 16*cells.length ∧ (∀ j, len ≤ j → (cellsBytes cells).getD j 0 = 0) ∧
    linked (rows ∘ select) start (padCells cells len) (len/rate+1) ∧
    let O := states (rows ∘ select) start (len/rate+1) (len/rate+1)
    (O 0,O 1) ≠ digestHalves (keccak256 (pre ++ (cellsBytes cells).take len))

def wrongCommand (X : Type) (rows : ι → Trace.Row) : Prop :=
  ∃ (ρ : X → E) (st : Nat → Nat → Tm X) (msg out : List (Tm X)),
    (out.length = 1 ∨ out.length = 2) ∧ (∀ cmd ∈ sponge st msg msg.length out, matched rows ρ cmd) ∧
    let d := digestHalves (keccak256 (cellsBytes (msg.map (Tm.eval ρ))))
    out.map (Tm.eval ρ) ≠ [d.1,d.2].take out.length

/-- One bound for the existence of either kind of wrong guest hash on the
same preselected stack, through the actual execution and the two final
Keccak openings. No assumed correct permutation or digest along the path. -/
theorem execution_bound (X : Type) (prog : LeanIsaProgram) (s : Sizes)
    (q : Column (verifierLayout prog s).stackLog) (P : Nat) (height : s.τ 5 = P+4)
    (rest : List (Option E)) (input : PublicInput) (W : SignedVerifier.WireProver) (h : List Ev) :
    SignedVerifier.rawExpect W (fun z : Option Nat × TablePoint.Observations => fun _ =>
      indE (z.1 = some (P+4) ∧ openings (P+4) (qkOf (verifierLayout prog s) q) z.2.2 ∧
        (wrongFinal (DerivedDigest.stackRow prog s q) ∨ wrongCommand X (DerivedDigest.stackRow prog s q))))
      (TablePoint.observedExecution (tablePhase rest) computedBytecodeValue (bytecodeWords prog)
        (publicInputDigest input)) h ≤ ExactZero.loss (P+4) + errE (24*(P+4)+938) := by
  apply le_trans _ (SharpExecution.equations P (qkOf (verifierLayout prog s) q) rest
    computedBytecodeValue (bytecodeWords prog) (publicInputDigest input) W h)
  apply DerivedDigest.raw_mono
  intro z _
  apply indE_mono
  rintro ⟨hz,opened,bad⟩
  refine ⟨hz,opened,fun claims => ?_⟩
  have valid := DerivedDigest.valid_rows prog s q (height.symm ▸ claims.2)
  rcases bad with ⟨pre,start,hist,cells,len,select,hlen,hz,ports,wrong⟩ |
    ⟨ρ,st,msg,out,width,ports,wrong⟩
  · exact wrong (final_digest valid hist cells len hlen hz select ports)
  · exact wrong (command_digest valid ρ st msg out width ports)

end AnnexC.GuestHashRows
