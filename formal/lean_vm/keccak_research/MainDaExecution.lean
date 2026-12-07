module

public import MainDaHash

@[expose] public section
namespace AnnexC.MainDaHash

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Data
open LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak

private theorem guard_ok {p : Prop} [Decidable p] {u : Unit} :
    (guard p : Option Unit) = some u ↔ p := by
  unfold guard
  split <;> simp_all

private theorem set_read {κ : Nat} {mem : MemoryImage κ} {r r' : Registers K} {o : K} {v : E}
    (h : execute mem r (.setConstant o v) = some r') :
    mem.read (r.fp*o) = some v ∧ r' = r.next := by
  simp only [execute, executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_ok,
    exists_const, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_,hr,rfl,rfl⟩ := h
  exact ⟨hr,rfl⟩

private theorem deref_read {κ : Nat} {mem : MemoryImage κ} {r r' : Registers K} {o1 o2 o3 : K}
    (h : execute mem r (.deref o1 o2 o3 .cell) = some r') :
    (∃ p v : E, mem.read (r.fp*o1) = some p ∧ IsInK p ∧
      mem.read (r.fp*o3) = some v ∧ mem.read (p.limb 0*o2) = some v) ∧ r' = r.next := by
  simp only [execute, executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, guard_ok,
    exists_const, Option.pure_def, Option.some.injEq, derefSource] at h
  obtain ⟨p,hp,hk,v,hv,w,ht,_,hw,hr⟩ := h
  have eq : w = v := guard_ok.mp hw
  exact ⟨⟨p,v,hp,hk,hv,eq ▸ ht⟩,hr.symm⟩

private def ins (i : Nat) := (block[i]?).getD (.setConstant (a 0) (k 0 0))
private def atSlot (fp : K) (i : Nat) : Registers K := ⟨a (15421+i),fp⟩

private theorem slotStep {κ : Nat} (mem : MemoryImage κ) (fp : K) (i : Fin 9) :
    step guestProgram mem (atSlot fp i) = execute mem (atSlot fp i) (ins i) :=
  step_of_fetch_eq_some (prog:=guestProgram) (r:=atSlot fp i) (ins:=ins i) (fetched i)

private theorem slotNext (fp : K) (i : Nat) : (atSlot fp i).next = atSlot fp (i+1) := by
  change (⟨g * g^(15421+i),fp⟩ : Registers K) = ⟨g^((15421+i)+1),fp⟩
  rw [pow_succ']

private theorem advance {κ : Nat} {mem : MemoryImage κ} {r r' : Registers K} (i : Fin 9)
    (h : execute mem r (ins i) = some r') : r' = r.next := by
  fin_cases i <;> first
    | exact (set_read h).2
    | exact (deref_read h).2
    | exact ((execute_keccak_eq_some_iff _ _ _ _ _ _ _ _ _ _ _).mp h).elim
        (fun _ ex => ex.elim (fun _ h => h.2.2.2))

private theorem steps {κ : Nat} {mem : MemoryImage κ} {fp : K} {last : Registers K}
    (ok : run guestProgram mem 9 (atSlot fp 0) = some last) (i : Fin 9) :
    execute mem (atSlot fp i) (ins i) = some (atSlot fp (i.val+1)) := by
  have suffix (j : Nat) (hj : j ≤ 9) : run guestProgram mem (9-j) (atSlot fp j) = some last := by
    induction j with
    | zero => exact ok
    | succ j ih =>
      have h := ih (by omega)
      rw [show 9-j = (9-(j+1))+1 by omega] at h
      rw [run_succ_of_ne_final (ne_final_of_run_succ h)] at h
      rw [slotStep mem fp ⟨j,by omega⟩] at h
      obtain ⟨r',he,hr⟩ := Option.bind_eq_some_iff.mp h
      have hn := advance ⟨j,by omega⟩ he
      rwa [hn,slotNext] at hr
  have h := suffix i (Nat.le_of_lt i.isLt)
  have hi := i.isLt
  rw [show 9-i.val = (8-i.val)+1 by omega] at h
  rw [run_succ_of_ne_final (ne_final_of_run_succ h), slotStep mem fp i] at h
  obtain ⟨r',he,-⟩ := Option.bind_eq_some_iff.mp h
  rw [advance i he] at he
  rwa [slotNext] at he

/-- The two words at the DA output pointer contain the complete digest of
the four words passed by this call, including its literal fourth zero word. -/
def Stored {κ : Nat} (mem : MemoryImage κ) (fp : K) : Prop :=
  ∃ x y z p : E, mem.read (fp*a 379) = some x ∧ mem.read (fp*a 380) = some y ∧
    mem.read (fp*a 381) = some z ∧ mem.read (fp*a 376) = some p ∧ IsInK p ∧
    let d := digestHalves (keccak256 (cellsBytes [x,y,z,0]))
    mem.read (p.limb 0*a 0) = some d.1 ∧ mem.read (p.limb 0*a 1) = some d.2

theorem stores_digest {κ : Nat} {mem : MemoryImage κ} {fp : K} {last : Registers K}
    (ok : run guestProgram mem 9 ⟨a 15421, fp⟩ = some last) : Stored mem fp := by
  have sets (i : Fin 6) : mem.read (fp * a (386+i.val)) =
      some (![word 1 0,0,0,0,0,word (2^63) 0] i) := by
    fin_cases i
    · exact (set_read (steps ok 0)).1
    · exact (set_read (steps ok 1)).1
    · exact (set_read (steps ok 2)).1
    · exact (set_read (steps ok 3)).1
    · exact (set_read (steps ok 4)).1
    · exact (set_read (steps ok 5)).1
  obtain ⟨x,y,z,hx,hy,hz,h0,h1⟩ := hash_at_call (steps ok 6) sets
  obtain ⟨⟨p,v,hp,pk,hv,ht⟩,-⟩ := deref_read (steps ok 7)
  obtain ⟨⟨q,w,hq,-,hw,hu⟩,-⟩ := deref_read (steps ok 8)
  change mem.read (fp*a 376) = some p at hp
  change mem.read (fp*a 376) = some q at hq
  obtain rfl : p = q := Option.some.inj (hp.symm.trans hq)
  obtain rfl : v = _ := Option.some.inj (hv.symm.trans h0)
  obtain rfl : w = _ := Option.some.inj (hw.symm.trans h1)
  exact ⟨x,y,z,p,hx,hy,hz,hp,pk,ht,hu⟩

private theorem remaining {κ : Nat} {mem : MemoryImage κ} {fp : K} (n i : Nat)
    (halt : run guestProgram mem n (atSlot fp i) = some (Registers.final guestProgram)) :
    9-i ≤ n := by
  induction n generalizing i with
  | zero =>
    by_contra! h
    have eq := congrArg Registers.pc (Option.some.inj halt)
    change addressOfIndex (15421+i) = addressOfIndex 524287 at eq
    have small : 15421+i ∈ Set.Iio (2^64-1 : Nat) := by change 15421+i < 2^64-1; omega
    have := gpow_injOn small (by decide : 524287 ∈ Set.Iio (2^64-1 : Nat)) eq
    omega
  | succ n ih =>
    by_cases hi : i < 9
    · rw [run_succ_of_ne_final (ne_final_of_run_succ halt), slotStep mem fp ⟨i,hi⟩] at halt
      obtain ⟨r',he,hrest⟩ := Option.bind_eq_some_iff.mp halt
      rw [advance ⟨i,hi⟩ he,slotNext] at hrest
      have := ih (i+1) hrest
      omega
    · omega

/-- Every visit to the first instruction in the deployed DA hash block. -/
def BindsVisits {prog : LeanIsaProgram} (t : Execution prog) : Prop :=
  ∀ (j : Nat) (fp : K), j ≤ t.stepCount →
    run prog t.memory j Registers.initial = some ⟨a 15421,fp⟩ → Stored t.memory fp

theorem valid_binds {input : PublicInput} {t : Execution guestProgram}
    (valid : ValidExecution guestProgram input t) : BindsVisits t := by
  intro j fp hj visit
  have h := valid.2
  rw [show t.stepCount = j+(t.stepCount-j) by omega, run_add, visit] at h
  change run guestProgram t.memory (t.stepCount-j) (atSlot fp 0) = _ at h
  have enough := remaining _ 0 h
  rw [show t.stepCount-j = 9+(t.stepCount-(j+9)) by omega] at h
  obtain ⟨mid,hm,-⟩ := run_prefix h
  exact stores_digest hm

open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- In the pinned random-permutation experiment, the concrete extractor returns
a valid guest execution binding the DA buffer at every executed visit, except
with the upstream query-dependent knowledge-soundness probability. -/
theorem extracted_da_bound (A : RandomPermutationAdversary) (Q : Nat)
    (budget : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    Pr{let z ← Substitution.experiment A}[z.accepted ∧ z.program = guestProgram ∧
      ¬ ∃ t : Execution z.program, transcriptExtractor z.program z.input z.transcript z.proof = some t ∧
        ValidExecution z.program z.input t ∧ BindsVisits t] ≤ knowledgeSoundnessBound Q := by
  refine (prEvent_mono _ _ _ ?_).trans (GuestSecurity.signed_knowledge A Q budget)
  rintro z ⟨ha,hp,bad⟩
  refine ⟨ha,?_⟩
  rintro ⟨t,ht,hv⟩
  refine bad ⟨t,ht,hv,?_⟩
  generalize z.program = prog at hp t hv ⊢
  subst prog
  exact valid_binds hv

end AnnexC.MainDaHash

