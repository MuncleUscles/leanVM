module

public import GuestSecurity
public import LeanVM.Guest.Ref.Keccak
public import LeanVM.Semantics.KeccakCells
import all Statement.Data.Bytecode
import all Statement.Data.Bytecode00

/-! The 64-byte DA commitment in the compiled aggregation guest at d3228718.
See guests/lean_ethereum.py:4984 and formal/Statement/Data/Bytecode00.lean:15472–15480. -/
@[expose] public section
namespace AnnexC.MainDaHash

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Data
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

def messageOperands : Fin 4 → K := ![a 379, a 380, a 381, a 387]

def call : LeanIsaInstruction :=
  .keccak messageOperands (a 386) (a 391) (a 387) (a 384) false false .two

def block : List LeanIsaInstruction := [
  .setConstant (a 386) (k 1 0), .setConstant (a 387) (k 0 0),
  .setConstant (a 388) (k 0 0), .setConstant (a 389) (k 0 0),
  .setConstant (a 390) (k 0 0), .setConstant (a 391) (k (2^63) 0),
  call, .deref (a 376) (a 0) (a 384) .cell, .deref (a 376) (a 1) (a 385) .cell]

set_option maxRecDepth 100000 in
theorem block_at_main : (f1c0.drop 720).take 9 = block := by rfl

private theorem padded (x y z : E) :
    padCells [x,y,z,0] 64 = [x,y,z,0,word 1 0,0,0,0,word (2^63) 0] := by
  simp [padCells, xorByte, padRead, rate, byteCell]

private def cellIndex : Fin 13 → Nat := ![379,380,381,387,386,387,388,389,391,387,388,389,390]

private theorem shifted (m n : Nat) : g^m*a n = a (m+n) := (pow_add g m n).symm

private theorem operand_index (c : Fin 13) :
    keccakInputCellOffset messageOperands (a 386) (a 391) (a 387) c = a (cellIndex c) := by
  fin_cases c
  · rfl
  · rfl
  · rfl
  · rfl
  · exact shifted 0 386
  · exact shifted 1 386
  · exact shifted 2 386
  · exact shifted 3 386
  · rfl
  · exact shifted 0 387
  · exact shifted 1 387
  · exact shifted 2 387
  · exact shifted 3 387

/-- At the compiled KECCAK, the two selected words equal the 256-bit digest of
the three runtime words and a zero word, given the six preceding SET values. -/
theorem hash_at_call {κ : Nat} {mem : MemoryImage κ} {r next : Registers K}
    (hexec : execute mem r call = some next)
    (sets : ∀ i : Fin 6, mem.read (r.fp * a (386+i.val)) =
      some (![word 1 0,0,0,0,0,word (2^63) 0] i)) :
    ∃ x y z : E, mem.read (r.fp*a 379) = some x ∧ mem.read (r.fp*a 380) = some y ∧
      mem.read (r.fp*a 381) = some z ∧
      let d := digestHalves (keccak256 (cellsBytes [x,y,z,0]))
      mem.read (r.fp*a 384) = some d.1 ∧ mem.read (r.fp*a 385) = some d.2 := by
  obtain ⟨I,O,hin,hout,hr,-⟩ := (execute_keccak_eq_some_iff _ _ _ _ _ _ _ _ _ _ _).mp hexec
  simp only [operand_index] at hin
  let full := cellsOfState (keccakF1600 (stateOfCells I false)) false
  let m := [I 0,I 1,I 2,0]
  have hs (c : Fin 13) (i : Fin 6) (addr : cellIndex c = 386+i.val) :
      I c = (![word 1 0,0,0,0,0,word (2^63) 0] i) := by
    exact Option.some.inj ((hin c).symm.trans (addr ▸ sets i))
  have hi : ∀ c : Fin 13, I c =
      (![I 0,I 1,I 2,0,word 1 0,0,0,0,word (2^63) 0,0,0,0,0] c) := by
    intro c
    fin_cases c <;> first
      | rfl
      | exact hs _ 0 rfl
      | exact hs _ 1 rfl
      | exact hs _ 2 rfl
      | exact hs _ 3 rfl
      | exact hs _ 4 rfl
      | exact hs _ 5 rfl
  have H := keccak_one (cells:=m) (len:=64) (I:=I) (O:=full) (by simp [m]) (by decide)
    (fun j hj => by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by simpa [m, cellsBytes] using hj)]
      rfl)
    (fun c _ => by
      rw [show padCells m 64 = _ from padded _ _ _, hi c]
      fin_cases c <;> rfl)
    (fun c hc => by rw [hi c]; fin_cases c <;> first | rfl | exact absurd hc (by decide))
    (fun _ _ => rfl)
  have digest := H.2
  rw [List.take_of_length_le (by simp [m,cellsBytes])] at digest
  refine ⟨I 0,I 1,I 2,hin 0,hin 1,hin 2, ?_⟩
  change _ = some (digestHalves (keccak256 (cellsBytes m))).1 ∧
    _ = some (digestHalves (keccak256 (cellsBytes m))).2
  rw [← digest]
  constructor
  · have h := hout 0 (by decide)
    rw [hr 0 (by decide)] at h
    simpa [call, a] using h
  · have h := hout 1 (by decide)
    rw [hr 1 (by decide)] at h
    simpa only [Fin.val_one, a, addressOfIndex, ← pow_add] using h

private def beforeMain := [f0c0,f0c1,f0c2,f0c3,f0c4,f0c5,f0c6,f0c7]

private theorem splitCode : blocks = beforeMain ++ f1c0 :: blocks.drop 9 := by rfl

set_option maxRecDepth 100000 in
private theorem before_count : beforeMain.flatten.length = 14701 := by
  simp only [beforeMain, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil]
  rfl

set_option maxRecDepth 100000 in
private theorem main_count : f1c0.length = 832 := by rfl

private theorem block_index (i : Fin 9) :
    blocks.flatten[15421+i.val]? = block[i.val]? := by
  have hi := i.isLt
  conv_lhs => rw [splitCode, List.flatten_append, List.flatten_cons]
  rw [List.getElem?_append_right (by rw [before_count]; omega), before_count,
      show 15421 + i.val - 14701 = 720+i.val by omega,
      List.getElem?_append_left (by rw [main_count]; omega)]
  have h := congrArg (fun l : List LeanIsaInstruction => l[i.val]?) block_at_main
  simpa [List.getElem?_take, hi] using h

private theorem arrayGet {α : Type} (l : List α) (n : Nat) (d : α) :
    l.toArray.getD n d = l[n]?.getD d := by
  simp [Array.getD]
  split <;> simp_all

/-- Every slot in the block is fetched from the original guest program. -/
theorem fetched (i : Fin 9) :
    guestProgram.fetch (addressOfIndex (15421+i.val)) =
      some ((block[i.val]?).getD (.setConstant (a 0) (k 0 0))) := by
  have h : 15421+i.val < 2^guestProgram.logSize := by
    change 15421+i.val < 524288
    have := i.isLt
    omega
  rw [guestProgram.fetch_gpow ⟨_,h⟩]
  change some (guestCode.getD _ _) = _
  rw [guestCode, arrayGet, block_index]

end AnnexC.MainDaHash
