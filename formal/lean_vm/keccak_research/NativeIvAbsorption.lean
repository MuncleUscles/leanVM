import NativeIvFiber

namespace AnnexC.IvHash
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor
open AnnexC.HeaderRisk
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

theorem walk_seed_risk (d : Digest256) (fs : List (KeccakState → KeccakState)) (log : Edges) (x : KeccakState) {H : Nat}
    (keep : ∀ f ∈ fs, prefixFiber f)
    (fresh : Common.forwardLookup log x = none) (hlen : log.length+fs.length ≤ H) (room : H < population KeccakState) :
    mean ((walk fs x).run log) (fun p => Rom.ind (Common.forwardLookup p.2 (seedInput (digestOf p.1) d) ≠ none)) ≤
      ((fs.length+1 : Nat):ℝ≥0∞) * ivCharge H := by
  induction fs generalizing log x with
  | nil =>
    rw [walk,fresh_mean log x fresh]
    simpa using fresh_step _ (seed_fiber d) log x fresh (by simpa using hlen) room
  | cons g fs ih =>
    let f := fun p : KeccakState × Edges => Rom.ind (Common.forwardLookup p.2 (seedInput (digestOf p.1) d) ≠ none)
    let k := ((fs.length+1 : Nat):ℝ≥0∞) * ivCharge H
    let hit := fun u => Common.forwardLookup ((x,u)::log) (g u) ≠ none
    rw [walk,StateT.run_bind]
    change mean (((perm x).run log) >>= _) f ≤ _
    rw [show ∀ {A B : Type} (a : ProbComp A) (g : A → ProbComp B) (h : B → ℝ≥0∞),
      mean (a >>= g) h = mean a (fun z => mean (g z) h) from fun a g h => OracleComp.tsum_prEvent_bind_mul ..]
    rw [fresh_mean log x fresh]
    calc
      _ ≤ ∑ u, forwardMass log x u * (Rom.ind (hit u) + k) := by
        apply Finset.sum_le_sum
        intro u _
        apply mul_le_mul_of_nonneg_left _ zero_le
        by_cases fr : Common.forwardLookup ((x,u)::log) (g u) = none
        · rw [Rom.ind_of_not (show ¬ hit u from fun no => no fr),zero_add]
          exact ih _ _ (fun f hf => keep f (by simp [hf])) fr (by simp only [List.length_cons] at hlen ⊢; omega)
        · rw [Rom.ind_of (show hit u from fr)]
          exact (mean_cap _ f 1 (fun _ => Rom.ind_le_one _)).trans le_self_add
      _ = (∑ u, forwardMass log x u * Rom.ind (hit u)) + k := by
        simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,normalized,one_mul]
      _ ≤ ivCharge H + k := add_le_add (fresh_step g (keep g (by simp)) log x fresh (by simp at hlen; omega) room) le_rfl
      _ = _ := by dsimp [k]; push_cast; ring

def firstBlock : Nat → List UInt8 → List UInt8
  | 0, data => padBlock data
  | _+1, data => data.take rate

def subsequent : Nat → List UInt8 → List (KeccakState → KeccakState)
  | 0, _ => []
  | n+1, data => absorbInput (firstBlock n (data.drop rate)) :: subsequent n (data.drop rate)

theorem subsequent_length (n : Nat) (data : List UInt8) : (subsequent n data).length = n := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih => simp [subsequent,ih]

theorem subsequent_fiber (n : Nat) (data : List UInt8) : ∀ f ∈ subsequent n data, prefixFiber f := by
  induction n generalizing data with
  | zero => simp [subsequent]
  | succ n ih =>
    intro f h
    rcases List.mem_cons.mp h with rfl | h
    · exact absorb_fiber _
    · exact ih _ f h

theorem absorb_walk (n : Nat) (v : KeccakState) (data : List UInt8) :
    absorbWith perm n v data = walk (subsequent n data) (absorbInput (firstBlock n data) v) := by
  induction n generalizing v data with
  | zero => rfl
  | succ n ih =>
    simp only [absorbWith,subsequent,walk,firstBlock,absorbBlockWith]
    apply congrArg (fun k => perm (absorbInput (data.take rate) v) >>= k)
    funext u
    exact ih _ _

theorem walk_length (fs : List (KeccakState → KeccakState)) (log : Edges) (x : KeccakState)
    (p : KeccakState × Edges) (hp : p ∈ support ((walk fs x).run log)) : p.2.length ≤ log.length+fs.length+1 := by
  induction fs generalizing x log with
  | nil => exact (forward_log log x p hp).1
  | cons g fs ih =>
    simp only [walk,StateT.run_bind,mem_support_bind_iff] at hp
    obtain ⟨u,hu,rest⟩ := hp
    have := (forward_log log x u hu).1
    have := ih u.2 (g u.1) rest
    simp only [List.length_cons]
    omega

def ivData (code : List K) := versionTag ++ code.flatMap K.toBytes
def initialIvQuery (code : List K) : KeccakState :=
  let data := ivData code
  absorbInput (firstBlock (data.length / rate) data) (Vector.replicate 25 0)

noncomputable def ivWalk (code : List K) : M KeccakState :=
  let data := ivData code
  walk (subsequent (data.length / rate) data) (initialIvQuery code)

theorem iv_exact (code : List K) : fiatShamirIvWith perm code = digestOf <$> ivWalk code := by
  unfold fiatShamirIvWith keccak256With
  rw [absorb_walk]
  rfl

theorem iv_seed_risk (code : List K) (d : Digest256) (log : Edges) {H : Nat}
    (fresh : Common.forwardLookup log (initialIvQuery code) = none)
    (hlen : log.length+(ivData code).length / rate ≤ H) (room : H < population KeccakState) :
    mean ((fiatShamirIvWith perm code).run log) (fun p => Rom.ind (Common.forwardLookup p.2 (seedInput p.1 d) ≠ none)) ≤
      (((ivData code).length / rate + 1 : Nat):ℝ≥0∞) * ivCharge H := by
  rw [iv_exact,StateT.run_map,mean_map']
  unfold ivWalk
  simpa only [subsequent_length] using walk_seed_risk d _ log (initialIvQuery code)
    (subsequent_fiber _ _) fresh (by simpa only [subsequent_length] using hlen) room

end AnnexC.IvHash
