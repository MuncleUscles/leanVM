import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-! Ordered allocation of visits in a halting leanISA execution to the announced
KECCAK table. Transcribes the control flow of Statement/LeanIsa.lean:314–318
at leanEthereum/leanVM@d3228718029c792de015f75f469624ba2ac8f080. The source
state is the pair of program counter and frame pointer. The caller supplies
the result of a fixed memory's step and the row's authenticated source state.
The admissible match may additionally require all 25 lanes and the actual
instruction's RAM ports. -/
namespace AnnexC.KeccakRowAssignment

variable {State : Type} [DecidableEq State]

def run (stop : State) (step : State → Option State) : Nat → State → Option State
  | 0, s => some s
  | n+1, s => if s = stop then none else (step s).bind (run stop step n)

theorem split_run (stop : State) (step : State → Option State) (a b : Nat) (s : State) :
    run stop step (a+b) s = (run stop step a s).bind (run stop step b) := by
  induction a generalizing s with
  | zero => simp [run]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [run]
    split
    · rfl
    · cases e : step s with
      | none => rfl
      | some v => exact ih v

private theorem unique_end {stop s : State} {step : State → Option State} {n m : Nat}
    (hn : run stop step n s = some stop) (hm : run stop step m s = some stop) : n = m := by
  have le (a b : Nat) (ha : run stop step a s = some stop) (hb : run stop step b s = some stop) : b ≤ a := by
    by_contra! h
    rw [show b = a+((b-a-1)+1) by omega, split_run, ha, Option.bind_some] at hb
    simp [run] at hb
  exact Nat.le_antisymm (le m n hm hn) (le n m hn hm)

/-- In the halting computation, a source state determines its execution time. -/
theorem time_of_state {stop s v : State} {step : State → Option State} {n i j : Nat}
    (halt : run stop step n s = some stop) (hj : j ≤ n)
    (hi : run stop step i s = some v) (hv : run stop step j s = some v) : i = j := by
  have tail := halt
  rw [show n = j+(n-j) by omega, split_run,hv,Option.bind_some] at tail
  have shorter : run stop step (i+(n-j)) s = some stop := by
    rw [split_run,hi,Option.bind_some,tail]
  have eq := unique_end shorter halt
  omega

variable {n rows : Nat}

/-- The least compatible committed row for each visit exists, is unique, and
gives an injection. Only matching visits consume table capacity. Duplicated
source keys and unused rows in the table are allowed. -/
theorem assign {stop start : State} {step : State → Option State}
    (halt : run stop step n start = some stop) (visits : Finset (Fin n))
    (source : Fin rows → State) (compatible : Fin n → Fin rows → Prop)
    (covered : ∀ j ∈ visits, ∃ i, run stop step j start = some (source i) ∧ compatible j i) :
    ∃ pick : {j // j ∈ visits} ↪ Fin rows,
      (∀ j, run stop step j.val start = some (source (pick j)) ∧ compatible j.val (pick j) ∧
        ∀ i, run stop step j.val start = some (source i) → compatible j.val i → pick j ≤ i) ∧
      (∀ other : {j // j ∈ visits} → Fin rows,
        (∀ j, run stop step j.val start = some (source (other j)) ∧ compatible j.val (other j) ∧
          ∀ i, run stop step j.val start = some (source i) → compatible j.val i → other j ≤ i) →
        other = pick) ∧ visits.card ≤ rows := by
  classical
  let eligible (j : Fin n) := Finset.univ.filter fun i =>
    run stop step j start = some (source i) ∧ compatible j i
  have ne (j : {j // j ∈ visits}) : (eligible j.val).Nonempty := by
    obtain ⟨i,hi⟩ := covered j j.property
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let sel (j : {j // j ∈ visits}) := (eligible j.val).min' (ne j)
  have spec (j : {j // j ∈ visits}) :=
    (Finset.mem_filter.mp (Finset.min'_mem (eligible j.val) (ne j))).2
  have least (j : {j // j ∈ visits}) (i : Fin rows)
      (h : run stop step j.val start = some (source i)) (c : compatible j i) : sel j ≤ i :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,c⟩)
  have inj : Function.Injective sel := by
    intro a b eq
    have ha : run stop step a.val start = some (source (sel a)) := (spec a).1
    have hb : run stop step b.val start = some (source (sel b)) := (spec b).1
    rw [eq] at ha
    exact Subtype.ext (Fin.ext (time_of_state halt b.val.isLt.le ha hb))
  let pick : {j // j ∈ visits} ↪ Fin rows := ⟨sel,inj⟩
  refine ⟨pick,(fun j => ⟨(spec j).1,(spec j).2,least j⟩),?_,?_⟩
  · intro other ho
    funext j
    exact le_antisymm ((ho j).2.2 _ (spec j).1 (spec j).2) (least j _ (ho j).1 (ho j).2.1)
  · simpa using Fintype.card_le_of_injective pick pick.injective

/-- Entries with a register match and the supplied lane/port relation. -/
noncomputable def matched (stop start : State) (step : State → Option State)
    (visits : Finset (Fin n)) (source : Fin rows → State) (compatible : Fin n → Fin rows → Prop) :
    Finset (Fin n) := by
  classical
  exact visits.filter fun j => ∃ i, run stop step j start = some (source i) ∧ compatible j i

/-- Also applies to an undersized or partially inconsistent table. At least
|visits| − rows calls lack a compatible row. All surviving calls have their
unique least-index allocation, with arbitrary repeated keys in the table. -/
theorem occupancy {stop start : State} {step : State → Option State}
    (halt : run stop step n start = some stop) (visits : Finset (Fin n))
    (source : Fin rows → State) (compatible : Fin n → Fin rows → Prop) :
    let live := matched stop start step visits source compatible
    visits.card - rows ≤ (visits \ live).card ∧
      ∃ pick : {j // j ∈ live} ↪ Fin rows,
        (∀ j, run stop step j.val start = some (source (pick j)) ∧ compatible j.val (pick j) ∧
          ∀ i, run stop step j.val start = some (source i) → compatible j.val i → pick j ≤ i) ∧
        (∀ other : {j // j ∈ live} → Fin rows,
          (∀ j, run stop step j.val start = some (source (other j)) ∧ compatible j.val (other j) ∧
            ∀ i, run stop step j.val start = some (source i) → compatible j.val i → other j ≤ i) →
          other = pick) ∧ live.card ≤ rows := by
  classical
  dsimp only
  let live := matched stop start step visits source compatible
  have subset : live ⊆ visits := Finset.filter_subset _ _
  obtain ⟨pick,least,unique,bound⟩ := assign halt live source compatible fun j hj =>
    (Finset.mem_filter.mp hj).2
  refine ⟨?_,pick,least,unique,bound⟩
  rw [Finset.card_sdiff_of_subset subset]
  omega

/- The order of limbs is Statement/LeanIsa.lean:164–169. It changes after
the ninth rate cell even in the even layout, because the capacity begins at
lane 17. The spare limb can contain any word. -/
def cellLanes (odd : Bool) (c : Nat) : Option Nat × Option Nat :=
  if 9 ≤ c ∨ (odd ∧ 1 ≤ c) then (some (2*c-1),some (2*c))
  else if odd then (none,some 0)
  else if c = 8 then (some 16,none)
  else (some (2*c),some (2*c+1))

def limb {W : Type} (lanes : Fin 25 → W) (spare : W) : Option Nat → W
  | none => spare
  | some i => if h : i < 25 then lanes ⟨i,h⟩ else spare

def cell {W : Type} (lanes : Fin 25 → W) (spare : W) (odd : Bool) (c : Fin 13) : W × W :=
  let p := cellLanes odd c
  (limb lanes spare p.1,limb lanes spare p.2)

def location (odd : Bool) (l : Fin 25) : Fin 13 × Bool :=
  if odd ∨ 17 ≤ l.val then (⟨(l.val+1)/2,by omega⟩,decide (l.val%2=0))
  else (⟨l.val/2,by omega⟩,decide (l.val%2=1))

private theorem inverse (odd : Bool) (l : Fin 25) :
    (if (location odd l).2 then (cellLanes odd (location odd l).1).2
      else (cellLanes odd (location odd l).1).1) = some l.val := by
  decide +revert

theorem read_lane {W : Type} (lanes : Fin 25 → W) (spare : W) (odd : Bool) (l : Fin 25) :
    let c := cell lanes spare odd (location odd l).1
    (if (location odd l).2 then c.2 else c.1) = lanes l := by
  dsimp only [cell]
  have h := inverse odd l
  cases e : (location odd l).2 <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at h ⊢ <;>
    rw [h] <;> simp [limb]

/-- A table row consists of source registers, 25 input lanes, a free limb,
and 25 output lanes. The last two components are kept even when only one or
two output cells are written by the instruction. -/
structure HashRow (S W : Type) where
  registers : S
  input : Fin 25 → W
  spare : W
  output : Fin 25 → W

def agrees {W : Type} (mem : Fin 13 → Option (W × W)) (odd : Bool) (lanes : Fin 25 → W) (free : W) :=
  ∀ c, mem c = some (cell lanes free odd c)

private theorem unique_lanes {W : Type} {mem : Fin 13 → Option (W × W)} {odd : Bool}
    {a b : Fin 25 → W} {u v : W} (ha : agrees mem odd a u) (hb : agrees mem odd b v) : a = b := by
  funext l
  let c := (location odd l).1
  have hc := Option.some.inj ((ha c).symm.trans (hb c))
  have := congrArg (fun z : W × W => if (location odd l).2 then z.2 else z.1) hc
  exact (read_lane a u odd l).symm.trans (this.trans (read_lane b v odd l))

def admissibleRow {W : Type} (table : Fin rows → HashRow State W)
    (reads : Fin n → Fin 13 → Option (W × W)) (layout : Fin n → Bool)
    (permutation : (Fin 25 → W) → Fin 25 → W) (extra : Fin n → Fin rows → Prop)
    (j : Fin n) (i : Fin rows) : Prop :=
  agrees (reads j) (layout j) (table i).input (table i).spare ∧
    (table i).output = permutation (table i).input ∧ extra j i

/-- Every surviving call has a distinct canonical row, all alternatives for
that call have identical full states, and a deficient table misses at least
the capacity deficit. No well-formedness of the entire table is assumed. -/
theorem checkedTable {W : Type} {stop start : State} {step : State → Option State}
    (halt : run stop step n start = some stop) (visits : Finset (Fin n)) (table : Fin rows → HashRow State W)
    (reads : Fin n → Fin 13 → Option (W × W)) (layout : Fin n → Bool)
    (permutation : (Fin 25 → W) → Fin 25 → W) (extra : Fin n → Fin rows → Prop) :
    let ok := admissibleRow table reads layout permutation extra
    let live := matched stop start step visits (fun i => (table i).registers) ok
    visits.card - rows ≤ (visits \ live).card ∧
      ∃ pick : {j // j ∈ live} ↪ Fin rows, live.card ≤ rows ∧ ∀ j,
        run stop step j.val start = some (table (pick j)).registers ∧ ok j.val (pick j) ∧
        ∀ i, run stop step j.val start = some (table i).registers → ok j.val i →
          pick j ≤ i ∧ (table (pick j)).input = (table i).input ∧ (table (pick j)).output = (table i).output := by
  obtain ⟨missing,pick,hp,_,bound⟩ := occupancy halt visits (fun i => (table i).registers)
    (admissibleRow table reads layout permutation extra)
  refine ⟨missing,pick,bound,?_⟩
  intro j
  obtain ⟨hr,good,least⟩ := hp j
  refine ⟨hr,good,?_⟩
  intro i time other
  have same := unique_lanes good.1 other.1
  exact ⟨least i time other,same,good.2.1.trans ((congrArg permutation same).trans other.2.1.symm)⟩

end AnnexC.KeccakRowAssignment
