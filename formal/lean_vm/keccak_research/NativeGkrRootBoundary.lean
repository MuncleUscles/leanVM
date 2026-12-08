import NativeGkrRootWord
import LeanVM.Protocol.Rpm.Paths
import LeanVM.Wire.ReadWrite

namespace AnnexC.GkrTransfer.Pow.RootBoundary
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private abbrev zeroState : KeccakState := Vector.replicate 25 0

def capacity (s : KeccakState) (i : Fin 8) : UInt64 :=
  Keccak.lane s (17 + i.val)

private theorem absorb_capacity (b : Bytes) (s : KeccakState) :
    capacity (absorbInput b s) = capacity s := by
  funext i
  have hi : 17 + i.val < 25 := by omega
  simp [capacity,absorbInput,Keccak.lane,Array.getD,hi]

private def words8 (s : KeccakState) : List UInt64 := (List.range 8).map (Keccak.lane s)
private def read4 (ws : List UInt64) : Digest256 := Vector.ofFn fun i => ws.getD i.val 0

private theorem read4_prefix (d : Digest256) (t : List UInt64) :
    read4 (d.toList ++ t) = d := by
  ext i hi
  simp [read4,List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hi : i < d.toList.length),hi]

def children (x : KeccakState) : Digest256 × Digest256 :=
  (read4 (words8 x),read4 ((words8 x).drop 4))

def targets (old : Edges) (root : Digest256) : List Digest256 :=
  root :: old.flatMap (fun e => [(children e.1).1,(children e.1).2])

@[simp] theorem target_count (old : Edges) (root : Digest256) :
    (targets old root).length = 1 + 2 * old.length := by
  unfold targets
  induction old with
  | nil => simp
  | cons e l ih => simp only [List.flatMap_cons,List.length_cons,List.length_append] at *; simp at *; omega

private theorem child_pair (a b : Digest256) :
    let msg := digestBytes a ++ digestBytes b
    children (absorbInput (padBlock msg) zeroState) = (a,b) := by
  dsimp only
  let msg := digestBytes a ++ digestBytes b
  let block := padBlock msg
  have len : msg.length = 64 := by simp [msg,digestBytes_length]
  have pre : block.take 64 = msg := by simpa [block,len] using Rpm.padBlock_take msg (by omega)
  have blk : block = (a.toList ++ b.toList).flatMap wordBytes ++ block.drop 64 := by
    rw [List.flatMap_append]
    change block = msg ++ _
    rw [← pre,List.take_append_drop]
  have lanes : words8 (absorbInput block zeroState) = a.toList ++ b.toList := by
    have low : words8 (absorbInput block zeroState) = (List.range 8).map (littleEndianLane block) := by
      apply List.map_congr_left
      intro i mem
      have hi := List.mem_range.mp mem
      have h25 : i < 25 := by omega
      have h17 : i < 17 := by omega
      simp [absorbInput,Keccak.lane,Array.getD,h25,h17,zeroState]
    rw [low]
    have eq := Wire.lanes_flatMap_wordBytes (block.drop 64) (a.toList ++ b.toList)
    rw [←blk] at eq
    simpa using eq
  change (read4 (words8 (absorbInput block zeroState)),read4 ((words8 (absorbInput block zeroState)).drop 4)) = _
  rw [lanes,read4_prefix,List.drop_left' (show a.toList.length = 4 from Vector.length_toList)]
  exact congrArg (fun d => (a,d)) (by simpa using read4_prefix b [])

private theorem lookup_pair {l : Edges} {x y : KeccakState}
    (seen : Common.forwardLookup l x = some y) : (x,y) ∈ l := by
  induction l with
  | nil => simp [Common.forwardLookup] at seen
  | cons e l ih =>
    obtain ⟨a,b⟩ := e
    by_cases h : a = x
    · subst a
      simp [Common.forwardLookup] at seen
      simp [seen]
    · exact List.mem_cons_of_mem _ (ih (by simpa [Common.forwardLookup,h] using seen))

private theorem node_child (old : Edges) (root d n s : Digest256) (q : Nat)
    (seen : RootWord.hashAt old (Rom.nodeInput n s q) = some d) : n ∈ targets old root := by
  have pair (a b : Digest256) (h : RootWord.hashAt old (digestBytes a ++ digestBytes b) = some d) :
      a ∈ targets old root ∧ b ∈ targets old root := by
    let msg := digestBytes a ++ digestBytes b
    let x := absorbInput (padBlock msg) zeroState
    have len : msg.length / rate = 0 := by simp [msg,digestBytes_length,rate]
    change keccak256With (m:=Option) (Common.forwardLookup old) msg = some d at h
    cases edge : Common.forwardLookup old x with
    | none =>
      change absorbBlockWith (m:=Option) (Common.forwardLookup old) zeroState (padBlock msg) = none at edge
      simp [keccak256With,len,absorbWith,edge] at h
    | some y =>
      have mem := lookup_pair edge
      have ch : children x = (a,b) := child_pair a b
      have lift (z) (hz : z ∈ [(children x).1,(children x).2]) : z ∈ targets old root :=
        List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(x,y),mem,hz⟩)
      exact ⟨lift a (by simp [ch]),lift b (by simp [ch])⟩
  unfold Rom.nodeInput at seen
  split at seen
  · exact (pair _ _ seen).1
  · exact (pair _ _ seen).2

/-- A new permutation answer can affect the old Merkle word only through
a named digest or the capacity of an old permutation input. -/
def marked (old : Edges) (root : Digest256) (u : KeccakState) : Prop :=
  digestOf u ∈ targets old root ∨ ∃ e ∈ old, capacity u = capacity e.1

def noHit (old : Edges) (root : Digest256) (F : KeccakState → Option KeccakState) : Prop :=
  ∀ x y, F x = some y → marked old root y → Common.forwardLookup old x = some y

private theorem absorb_back (old : Edges) (root : Digest256) (F : KeccakState → Option KeccakState)
    (safe : noHit old root F) : ∀ n st data last, marked old root last →
    absorbWith (m:=Option) F n st data = some last →
    absorbWith (m:=Option) (Common.forwardLookup old) n st data = some last ∧
      ∃ e ∈ old, capacity st = capacity e.1 := by
  intro n
  induction n with
  | zero =>
    intro st data last markedLast seen
    have back := safe (absorbInput (padBlock data) st) last seen markedLast
    exact ⟨back,⟨(_,last),lookup_pair back,(absorb_capacity _ _).symm⟩⟩
  | succ n ih =>
    intro st data last markedLast seen
    obtain ⟨u,first,tail⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨later,e,mem,cap⟩ := ih u _ last markedLast tail
    have back := safe (absorbInput (data.take rate) st) u first (Or.inr ⟨e,mem,cap⟩)
    exact ⟨Option.bind_eq_some_iff.mpr ⟨u,back,later⟩,⟨(_,u),lookup_pair back,(absorb_capacity _ _).symm⟩⟩

private theorem hash_back (old : Edges) (root : Digest256) (F : KeccakState → Option KeccakState)
    (safe : noHit old root F) (bs : Bytes) (d : Digest256) (target : d ∈ targets old root)
    (seen : keccak256With (m:=Option) F bs = some d) : RootWord.hashAt old bs = some d := by
  obtain ⟨u,hu,hd⟩ := Option.bind_eq_some_iff.mp seen
  have eq : digestOf u = d := Option.some.inj hd
  have back := (absorb_back old root F safe _ _ _ _ (Or.inl (eq ▸ target)) hu).1
  exact Option.bind_eq_some_iff.mpr ⟨u,back,hd⟩

private theorem climb_back (old : Edges) (root : Digest256) (F : KeccakState → Option KeccakState)
    (safe : noHit old root F) : ∀ (path : List Digest256) (n d : Digest256) (q : Nat),
      d ∈ targets old root → climbWithHash (m:=Option) (keccak256With (m:=Option) F) n q path = some d →
      climbWithHash (m:=Option) (RootWord.hashAt old) n q path = some d ∧ n ∈ targets old root := by
  intro path
  induction path with
  | nil =>
    intro n d q hd seen
    have eq : n = d := Option.some.inj seen
    exact ⟨seen,eq ▸ hd⟩
  | cons s ss ih =>
    intro n d q hd seen
    rw [Rom.climb_cons,Option.bind_eq_some_iff] at seen
    obtain ⟨p,hp,hc⟩ := seen
    obtain ⟨back,wanted⟩ := ih _ _ _ hd hc
    have node := hash_back old root F safe _ p wanted hp
    exact ⟨(Rom.climb_cons ..).trans (Option.bind_eq_some_iff.mpr ⟨p,node,back⟩),node_child old root p n s q node⟩

/-- Includes an arbitrary number of full leaf-hash blocks, the final padding
block, both branch orientations, and the verifier's actual shape checks. -/
theorem opening_back (old : Edges) (root : Digest256) (F : KeccakState → Option KeccakState)
    (safe : noHit old root F) (ht w q : Nat) (o : Opening)
    (seen : openOneWithHash (m:=Option) (keccak256With (m:=Option) F) root ht w q o = some true) :
    openOneWithHash (m:=Option) (RootWord.hashAt old) root ht w q o = some true := by
  rw [Rom.openOne_eq_some_true_iff] at seen ⊢
  obtain ⟨hw,hp,d,leaf,path⟩ := seen
  obtain ⟨back,hit⟩ := climb_back old root F safe _ _ _ _ (by simp [targets]) path
  exact ⟨hw,hp,d,hash_back old root F safe _ _ hit leaf,back⟩

private theorem absorb_mono (F G : KeccakState → Option KeccakState)
    (ext : ∀ x y, F x = some y → G x = some y) :
    ∀ n st data last, absorbWith (m:=Option) F n st data = some last →
      absorbWith (m:=Option) G n st data = some last := by
  intro n
  induction n with
  | zero => intro st data last seen; exact ext _ _ seen
  | succ n ih =>
    intro st data last seen
    obtain ⟨u,first,tail⟩ := Option.bind_eq_some_iff.mp seen
    exact Option.bind_eq_some_iff.mpr ⟨u,ext _ _ first,ih _ _ _ tail⟩

private theorem hash_mono (F G : KeccakState → Option KeccakState)
    (ext : ∀ x y, F x = some y → G x = some y) (bs : Bytes) (d : Digest256)
    (seen : keccak256With (m:=Option) F bs = some d) : keccak256With (m:=Option) G bs = some d := by
  obtain ⟨u,hu,hd⟩ := Option.bind_eq_some_iff.mp seen
  exact Option.bind_eq_some_iff.mpr ⟨u,absorb_mono F G ext _ _ _ _ hu,hd⟩

/-- All positions of the extracted word are stable, including default rows.
The equality requires neither injectivity of the cached byte hash nor an
assumption that a leaf was already exposed at the commitment boundary. -/
theorem word_stable (old : Edges) (root : Digest256) (F : KeccakState → Option KeccakState)
    (ext : ∀ x y, Common.forwardLookup old x = some y → F x = some y)
    (safe : noHit old root F) (ht w : Nat) :
    Rom.extract (RootWord.hashAt old) root ht w = Rom.extract (keccak256With (m:=Option) F) root ht w := by
  funext q
  unfold Rom.extract
  apply congrArg (fun A => Rom.pickLeaf A w)
  funext o
  apply propext
  exact ⟨Rom.openOne_mono (hash_mono _ _ ext),opening_back old root F safe ht w q o⟩

/-- Worst-case fraction of the full permutation state space marked by a
commitment transcript of n distinct or repeated entries. -/
noncomputable def charge (n : Nat) : ℝ≥0∞ :=
  ((1+2*n : Nat):ℝ≥0∞) * (2:ℝ≥0∞)⁻¹^256 + (n:ℝ≥0∞)*(2:ℝ≥0∞)⁻¹^512

private theorem digest_mass (v : Digest256) :
    (∑ u : KeccakState, Rom.ind (digestOf u = v)) / Fintype.card KeccakState ≤ (2:ℝ≥0∞)⁻¹^256 := by
  let t : Fin 4 → UInt64 := fun i => v[i]
  have coord (u : KeccakState) (i : Fin 4) : (digestOf u)[i] = firstFour u i := by
    fin_cases i <;> rfl
  have pt (u : KeccakState) : Rom.ind (digestOf u = v) ≤ Rom.ind (firstFour u = t) := by
    apply Rom.ind_mono
    intro h
    exact funext fun i => (coord u i).symm.trans (congrArg (fun d : Digest256 => d[i]) h)
  exact (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ => pt u) _).trans (prefix_mass t).le


private theorem capacity_mass (c : Fin 8 → UInt64) :
    (∑ u : KeccakState, Rom.ind (capacity u = c)) / Fintype.card KeccakState = (2:ℝ≥0∞)⁻¹^512 := by
  have he (u) : (Rom.splitEquiv 17 (by decide) u).2 = capacity u :=
    funext (Rom.splitEquiv_snd 17 (by decide) u)
  have size := Rom.sum_snd_div (Rom.splitEquiv 17 (by decide)) fun s => Rom.ind (s = c)
  simp only [he] at size
  rw [size,Fintype.sum_eq_single c (fun _ ne => Rom.ind_of_not ne),Rom.ind_of rfl,
    Fintype.card_fun,Fintype.card_fin,Rom.card_uint64,←pow_mul,Nat.cast_pow,
    Nat.cast_ofNat,one_div,ENNReal.inv_pow]

private theorem list_mass {β : Type} (L : List β) (f : KeccakState → β) (b : ℝ≥0∞)
    (one : ∀ v, (∑ u : KeccakState, Rom.ind (f u = v)) / Fintype.card KeccakState ≤ b) :
    (∑ u : KeccakState, Rom.ind (f u ∈ L)) / Fintype.card KeccakState ≤ (L.length:ℝ≥0∞)*b := by
  have pt (u) : Rom.ind (f u ∈ L) ≤ (L.map (fun v => Rom.ind (f u = v))).sum := by
    exact (Rom.ind_mono (q:=∃ v ∈ L, f u = v) (fun h => ⟨_,h,rfl⟩)).trans (Rom.ind_exists_le L _)
  apply (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ => pt u) _).trans
  rw [Rom.sum_list_sum_comm,div_eq_mul_inv,←List.sum_map_mul_right]
  simpa only [←div_eq_mul_inv] using Rom.list_sum_le L (fun v => (∑ u : KeccakState, Rom.ind (f u=v)) / Fintype.card KeccakState) b (fun v _ => one v)

theorem marked_mass (old : Edges) (root : Digest256) :
    (∑ u : KeccakState, Rom.ind (marked old root u)) / Fintype.card KeccakState ≤ charge old.length := by
  let caps := old.map (fun e => capacity e.1)
  have pt (u) : Rom.ind (marked old root u) ≤ Rom.ind (digestOf u ∈ targets old root) + Rom.ind (capacity u ∈ caps) := by
    by_cases h : marked old root u
    · rcases h with left | ⟨e,he,eq⟩
      · rw [Rom.ind_of left]; exact (Rom.ind_le_one _).trans le_self_add
      · have mem : capacity u ∈ caps := List.mem_map.mpr ⟨e,he,eq.symm⟩
        rw [Rom.ind_of mem]; exact (Rom.ind_le_one _).trans le_add_self
    · rw [Rom.ind_of_not h]; exact zero_le
  apply (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ => pt u) _).trans
  rw [Finset.sum_add_distrib,ENNReal.add_div]
  simpa only [charge,caps,target_count,List.length_map] using
    add_le_add (list_mass (targets old root) digestOf _ digest_mass)
      (list_mass caps capacity _ (fun c => (capacity_mass c).le))

/-- Fresh forward calls sample without replacement. Only the finite initial
target set enters the numerator, even when later queries depend on answers. -/
theorem fresh_mark (old live : Edges) (root : Digest256) (x : KeccakState) {H : Nat}
    (fresh : Common.forwardLookup live x = none) (hlen : live.length ≤ H) (room : H < population KeccakState) :
    (∑ u, forwardMass live x u * Rom.ind (marked old root u)) ≤ correction KeccakState H * charge old.length :=
  (dominated live x fresh hlen room _).trans (mul_le_mul_of_nonneg_left (marked_mass _ _) zero_le)

end AnnexC.GkrTransfer.Pow.RootBoundary
