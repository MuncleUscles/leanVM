import NativeBusPrehistory

namespace AnnexC.IvHash
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

def firstFour (u : KeccakState) (i : Fin 4) : UInt64 := Keccak.lane u i

def prefixFiber (f : KeccakState → KeccakState) : Prop :=
  ∀ v, ∃ t, ∀ u, f u = v → firstFour u = t

def absorbInput (block : List UInt8) (u : KeccakState) : KeccakState :=
  Vector.ofFn fun i => if i.val < 17 then Keccak.lane u i ^^^ littleEndianLane block i else Keccak.lane u i

def digestOf (u : KeccakState) : Digest256 :=
  #v[Keccak.lane u 0, Keccak.lane u 1, Keccak.lane u 2, Keccak.lane u 3]

theorem absorb_fiber (block : List UInt8) : prefixFiber (absorbInput block) := by
  intro v
  refine ⟨fun i => Keccak.lane v i ^^^ littleEndianLane block i, ?_⟩
  rintro u rfl
  funext i
  fin_cases i <;> simp [firstFour,absorbInput,Keccak.lane,Array.getD,UInt64.xor_assoc]

theorem seed_fiber (d : Digest256) : prefixFiber (fun u => seedInput (digestOf u) d) := by
  intro v
  refine ⟨firstFour v, ?_⟩
  rintro u rfl
  funext i
  fin_cases i <;> simp [firstFour,seedInput,digestOf,Keccak.lane,Array.getD]

theorem prefix_mass (t : Fin 4 → UInt64) :
    (∑ u : KeccakState, Rom.ind (firstFour u = t)) / Fintype.card KeccakState = (2:ℝ≥0∞)⁻¹ ^ 256 := by
  have he (u) : (Rom.splitEquiv 4 (by decide) u).1 = firstFour u :=
    funext (Rom.splitEquiv_fst 4 (by decide) u)
  have size := Rom.sum_fst_div (Rom.splitEquiv 4 (by decide)) fun s => Rom.ind (s = t)
  simp only [he] at size
  rw [size,Fintype.sum_eq_single t (fun _ ne => Rom.ind_of_not ne),Rom.ind_of rfl,
    Fintype.card_fun,Fintype.card_fin,Rom.card_uint64,←pow_mul,Nat.cast_pow,
    Nat.cast_ofNat,one_div,ENNReal.inv_pow]

private theorem cached_input {A : Type} [DecidableEq A] (log : List (A × A)) (x : A)
    (cached : Common.forwardLookup log x ≠ none) : x ∈ log.map Prod.fst := by
  induction log with
  | nil => exact False.elim (cached rfl)
  | cons e l ih =>
    by_cases same : e.1 = x
    · simp [same]
    · have h : Common.forwardLookup l x ≠ none := by simpa [Common.forwardLookup,same] using cached
      exact List.mem_cons_of_mem _ (ih h)

noncomputable def ivCharge (H : Nat) : ℝ≥0∞ :=
  correction KeccakState H * (((H+1 : Nat) : ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 256)

theorem fresh_step (g : KeccakState → KeccakState) (fib : prefixFiber g) (log : Edges) (x : KeccakState)
    {H : Nat} (fresh : Common.forwardLookup log x = none) (hlen : log.length ≤ H) (room : H < population KeccakState) :
    (∑ u, forwardMass log x u * Rom.ind (Common.forwardLookup ((x,u)::log) (g u) ≠ none)) ≤ ivCharge H := by
  classical
  choose t ht using fib
  let C := (x :: log.map Prod.fst).map t
  let hit := fun u => Common.forwardLookup ((x,u)::log) (g u) ≠ none
  have pt (u : KeccakState) : Rom.ind (hit u) ≤ (C.map (fun v => Rom.ind (firstFour u = v))).sum := by
    apply (Rom.ind_mono (q:=∃ v ∈ C, firstFour u = v) ?_).trans (Rom.ind_exists_le C _)
    intro h
    exact ⟨_,List.mem_map_of_mem (cached_input _ _ h),ht (g u) u rfl⟩
  apply (dominated log x fresh hlen room (fun u => Rom.ind (hit u))).trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    _ ≤ (∑ u, (C.map (fun v => Rom.ind (firstFour u = v))).sum) / Fintype.card KeccakState :=
      ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ => pt u) _
    _ = (C.map (fun v => (∑ u : KeccakState, Rom.ind (firstFour u = v)) / Fintype.card KeccakState)).sum := by
      rw [Rom.sum_list_sum_comm,div_eq_mul_inv,←List.sum_map_mul_right]
      simp only [div_eq_mul_inv]
    _ ≤ (C.length : ℝ≥0∞) * (2:ℝ≥0∞)⁻¹ ^ 256 := Rom.list_sum_le _ _ _ (fun v _ => (prefix_mass v).le)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast (show C.length ≤ H+1 by simpa [C] using Nat.add_le_add_right hlen 1)
end AnnexC.IvHash
