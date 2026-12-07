module

public import HonestTable
public import Statement.Prover.Columns

/-! Read padded paths directly from the column arrays returned by the pinned
executable witness builder. Columns are selected with the native layout constants. -/

@[expose] public section
namespace AnnexC.ProverColumns

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Rows Witness)

def height (w : Witness) : Nat := w.layout.tableLogHeights.getD opKeccak 0

def column (w : Witness) (i : Nat) : K := (w.cols.getD qkeccak #[]).getD i 0

def output (w : Witness) (x : Nat) : KeccakState :=
  Vector.ofFn fun l : Fin 25 =>
    ((w.cols.getD (globalColumnBases.getD opKeccak 0 + keccakOut + l.val) #[]).getD x 0).lane

private theorem outside (R : Array (Array K)) {x : Nat} (hx : R.size ≤ x) :
    Prover.inState R x = Prover.zeroState := by
  apply Vector.ext
  intro i hi
  simp [Prover.inState,Prover.cellAt,Prover.zeroState,Array.getElem?_eq_none hx]
  rfl

private theorem middle (R : Array (Array K)) (h : Nat) {x : Nat} (hx : x < 2^h) :
    (Prover.midStates R h).getD x Prover.zeroState = Prover.segment 0 (Prover.inState R x) := by
  simp only [Prover.midStates,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,hx,dite_true,
    Option.getD_some]
  split_ifs with hr
  · rfl
  · rw [outside R (by omega)]

private theorem lastState (R : Array (Array K)) (h : Nat) {x : Nat} (hx : x < 2^h) :
    (Prover.outStates R (Prover.midStates R h)).getD x Prover.zeroState =
      keccakF1600 (Prover.inState R x) := by
  have size : (Prover.midStates R h).size = 2^h := by simp [Prover.midStates]
  have xm : x < (Prover.midStates R h).size := size.symm ▸ hx
  have hm := middle R h hx
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem xm,Option.getD_some] at hm
  have join (s : KeccakState) : Prover.segment 1 (Prover.segment 0 s) = keccakF1600 s := by
    unfold Prover.segment keccakF1600
    rw [← List.foldl_append]
    rfl
  simp only [Prover.outStates,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,xm,dite_true,
    Option.getD_some,Fin.getElem_fin]
  split_ifs with hr
  · rw [hm,join]
  · rw [outside R (by omega),join]

private theorem atSlot (R : Array (Array K)) (h : Nat) {x k : Nat}
    (hx : x < 2^h) (hk : k < 64) :
    (Prover.qkeccakColumn R h (Prover.midStates R h)).getD (x + 2^h*k) 0 =
      (if k < 25 then Prover.cellAt R x (15+k)
       else if k < 50 then Prover.laneK ((Prover.midStates R h).getD x Prover.zeroState) (k-25)
       else Prover.cellAt R x (k-50)) := by
  have bound : x + 2^h*k < 2^(h+6) := by
    rw [pow_add]
    exact (Nat.add_lt_add_right hx _).trans_le (by
      rw [Nat.add_comm,← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega))
  simp only [Prover.qkeccakColumn,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,bound,
    dite_true,Option.getD_some,Nat.add_mul_div_left _ _ (by positivity : 0 < 2^h),
    Nat.div_eq_of_lt hx,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

private theorem build_col {κ : Nat} (img : MemoryImage κ) (acc : Rows) (layout : Layout) :
    column (Prover.buildWitness img acc layout) = fun i =>
      (Prover.qkeccakColumn (acc.tabs.getD 5 #[]) (layout.tableLogHeights.getD 5 0)
        (Prover.midStates (acc.tabs.getD 5 #[]) (layout.tableLogHeights.getD 5 0))).getD i 0 := by
  funext i
  simp only [column,Prover.buildWitness,Prover.colsOf,qkeccak,Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn,show 4 < 158 by decide,dite_true,Option.getD_some]
  simp [Prover.columnAt,Array.getD_eq_getD_getElem?]

private theorem dispatch {κ : Nat} (img : MemoryImage κ) (acc : Rows) (logs : List Nat)
    (mids outs : Array KeccakState) {l : Nat} (hl : l < 25) :
    Prover.columnAt img acc logs mids outs (106+l) =
      Array.ofFn (n := 2^logs.getD 5 0) fun x => Prover.laneK (outs.getD x.val Prover.zeroState) l := by
  have tab : Prover.tableIndexOf (106+l) = 5 := by
    simp [Prover.tableIndexOf,show ¬106+l<18 by omega,show ¬106+l<31 by omega,
      show ¬106+l<38 by omega,show ¬106+l<52 by omega,show ¬106+l<66 by omega]
  have base : globalColumnBases.getD 5 0 = 66 := by decide
  simp only [Prover.columnAt,ite_eq_right (show 106+l ≠ 0 by omega),
    ite_eq_right (show 106+l ≠ 1 by omega),ite_eq_right (show 106+l ≠ 2 by omega),
    ite_eq_right (show 106+l ≠ 3 by omega),ite_eq_right (show 106+l ≠ 4 by omega),
    tab,base,show 106+l-66 = 40+l by omega]
  rw [ite_eq_left (show True ∧ 40 ≤ 40+l ∧ 40+l<65 from ⟨trivial,by omega,by omega⟩),
    Nat.add_sub_cancel_left]

private theorem lane_at (s : KeccakState) {l : Nat} (hl : l < 25) :
    (K.ofLane (Keccak.lane s l)).lane = s[l] := lane_eq s hl

private theorem first_segment (s : KeccakState) : Prover.segment 0 s = roundsFrom 0 12 s := rfl

private theorem build_out {κ : Nat} (img : MemoryImage κ) (acc : Rows) (layout : Layout)
    {x : Nat} (hx : x < 2^(layout.tableLogHeights.getD 5 0)) :
    output (Prover.buildWitness img acc layout) x =
      keccakF1600 (Prover.inState (acc.tabs.getD 5 #[]) x) := by
  let R := acc.tabs.getD 5 #[]
  let h := layout.tableLogHeights.getD 5 0
  let outs := Prover.outStates R (Prover.midStates R h)
  apply Eq.trans (b := outs.getD x Prover.zeroState) _ (lastState R h hx)
  apply Vector.ext
  intro l hl
  have ki : globalColumnBases.getD opKeccak 0 + keccakOut = 106 := by decide
  have len : 106+l<158 := by omega
  simp only [output,Vector.getElem_ofFn,Prover.buildWitness,ki,Prover.colsOf,
    Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,len,dite_true,Option.getD_some,
    dispatch _ _ _ _ _ hl,hx,Prover.laneK]
  simpa only [outs,R,h,Array.getD_eq_getD_getElem?] using
    lane_at (outs.getD x Prover.zeroState) hl

private theorem build_height {κ : Nat} (img : MemoryImage κ) (acc : Rows) (layout : Layout) :
    height (Prover.buildWitness img acc layout) = layout.tableLogHeights.getD 5 0 := rfl

/-- Every row read from the actual witness arrays has the native middle state
and output, including padding rows beyond the size of the opcode table. -/
theorem build_rows {κ : Nat} (img : MemoryImage κ) (acc : Rows) (layout : Layout)
    (x : Fin (2^(height (Prover.buildWitness img acc layout)))) :
    let w := Prover.buildWitness img acc layout
    let s := Prover.inState (acc.tabs.getD 5 #[]) x
    Native.row (height w) (column w) (output w) x = (s,keccakF1600 s) ∧
      KeccakGkr.inState (height w) (column w) 1 x = roundsFrom 0 12 s := by
  dsimp only
  have hx : x.val < 2^(layout.tableLogHeights.getD 5 0) := x.isLt
  have input : KeccakGkr.inState (height (Prover.buildWitness img acc layout)) (column (Prover.buildWitness img acc layout)) 0 x =
      Prover.inState (acc.tabs.getD 5 #[]) x := by
    apply Vector.ext
    intro i hi
    rw [build_col]
    simp only [KeccakGkr.inState,Vector.getElem_ofFn,build_height,Nat.mul_zero,Nat.zero_add,atSlot _ _ hx (by omega : i < 64),ite_eq_left hi,
      Prover.inState]
  refine ⟨Prod.ext input (build_out img acc layout hx),?_⟩
  apply Vector.ext
  intro i hi
  rw [build_col]
  simp only [KeccakGkr.inState,Vector.getElem_ofFn,build_height,
    Nat.mul_one,atSlot _ _ hx (by omega : 25+i<64),ite_eq_right (show ¬25+i<25 by omega),
    ite_eq_left (show 25+i<50 by omega),Nat.add_sub_cancel_left,middle _ _ hx,Prover.laneK]
  rw [first_segment]
  exact lane_at (roundsFrom 0 12 (Prover.inState (acc.tabs.getD 5 #[]) x)) hi

/-- No idealized table argument: the verifier-facing arrays come from the
pinned prover's public witness constructor for a bytecode execution. The caller
supplies the path. Replay checks every absorb input and consumes the entire path. -/
theorem witness_replay {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    {w : Witness} (hw : Prover.witness? prog input t = some w)
    (path : List (Fin (2^(height w)))) {msg : List UInt8} {digest : Digest256}
    (ok : Trace.replay msg (path.map (Native.row (height w) (column w) (output w))) = some digest) :
    path.length = msg.length / rate + 1 ∧ digest = keccak256 msg := by
  obtain ⟨count,correct⟩ := Trace.replay_sound ok
  refine ⟨by simpa using count,correct ?_⟩
  intro r hr
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hr
  unfold Prover.witness? at hw
  dsimp only at hw
  split at hw <;> try contradiction
  split at hw <;> try contradiction
  split at hw <;> try contradiction
  obtain ⟨layout,_,hw⟩ := Option.map_eq_some_iff.mp hw
  subst w
  rw [(build_rows _ _ layout x).1]
  rfl

end AnnexC.ProverColumns
