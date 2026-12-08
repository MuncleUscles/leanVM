import NativeGkrRootLeaf

namespace AnnexC.GkrTransfer.Pow.RootSeparation
open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.BusFloor
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private abbrev out (y : KeccakState) := (LeanVM.KState.toRpm y).1.1
private abbrev cap (y : KeccakState) := (LeanVM.KState.toRpm y).2

structure Safe (log : Edges) : Prop where
  digest : ∀ a ∈ log, ∀ b ∈ log, out a.2 = out b.2 → a = b
  capacity : ∀ a ∈ log, ∀ b ∈ log, cap a.2 = cap b.2 → a.2 = b.2
  origin : ∀ a ∈ log, cap a.2 ≠ Common.KState.zero.2

private theorem lookup_pair {W : Type} [DecidableEq W] {log : Common.PermutationEdges W} {x y : W}
    (seen : Common.forwardLookup log x = some y) : (x,y) ∈ log := by
  induction log with
  | nil => simp [Common.forwardLookup] at seen
  | cons p l ih =>
    rcases p with ⟨k,v⟩
    by_cases h : k=x
    · subst k
      simp [Common.forwardLookup] at seen
      subst v; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [Common.forwardLookup,h] using seen))

private theorem edge {log : Edges} {x y : Common.KState} (seen : RootLeaf.bytes log x = some y) :
    (LeanVM.Rpm.KState.ofRpm x,LeanVM.Rpm.KState.ofRpm y) ∈ log := by
  obtain ⟨u,h,rfl⟩ := Option.map_eq_some_iff.mp seen
  rw [LeanVM.Rpm.ofRpm_toRpm]
  exact lookup_pair h

attribute [local irreducible] LeanVM.Rpm.KState.ofRpm LeanVM.KState.toRpm RootLeaf.bytes

theorem separated {log : Edges} (safe : Safe log) : RootLeaf.Separated (RootLeaf.bytes log) := by
  have dout (u : Common.KState) : out (LeanVM.Rpm.KState.ofRpm u) = u.1.1 :=
    congrArg (fun z : Common.KState => z.1.1) (LeanVM.Rpm.toRpm_ofRpm u)
  have cout (u : Common.KState) : cap (LeanVM.Rpm.KState.ofRpm u) = u.2 :=
    congrArg (fun z : Common.KState => z.2) (LeanVM.Rpm.toRpm_ofRpm u)
  have back (u v : Common.KState) (eq : LeanVM.Rpm.KState.ofRpm u = LeanVM.Rpm.KState.ofRpm v) : u=v := by
    simpa only [LeanVM.Rpm.toRpm_ofRpm] using congrArg LeanVM.KState.toRpm eq
  constructor
  · intro x y u v hx hy hd
    have e := safe.digest (LeanVM.Rpm.KState.ofRpm x,LeanVM.Rpm.KState.ofRpm u) (@edge log x u hx)
      (LeanVM.Rpm.KState.ofRpm y,LeanVM.Rpm.KState.ofRpm v) (@edge log y v hy) ((dout u).trans (hd.trans (dout v).symm))
    exact ⟨back x y (Prod.mk.inj e).1,back u v (Prod.mk.inj e).2⟩
  · intro x y u v hx hy hc
    exact back u v (safe.capacity (LeanVM.Rpm.KState.ofRpm x,LeanVM.Rpm.KState.ofRpm u) (@edge log x u hx)
      (LeanVM.Rpm.KState.ofRpm y,LeanVM.Rpm.KState.ofRpm v) (@edge log y v hy) ((cout u).trans (hc.trans (cout v).symm)))
  · intro x u hx eq
    exact safe.origin (LeanVM.Rpm.KState.ofRpm x,LeanVM.Rpm.KState.ofRpm u) (@edge log x u hx) ((cout u).trans eq)

def collision (log : Edges) (u : KeccakState) : Prop :=
  out u ∈ log.map (fun p => out p.2) ∨ cap u ∈ Common.KState.zero.2 :: log.map (fun p => cap p.2)

private theorem push {log : Edges} (ok : Safe log) (x u : KeccakState) (fresh : ¬collision log u) :
    Safe ((x,u)::log) := by
  have hd {p : KeccakState × KeccakState} (hp : p ∈ log) : out u ≠ out p.2 :=
    fun e => fresh (Or.inl (List.mem_map.mpr ⟨p,hp,e.symm⟩))
  have hc {p : KeccakState × KeccakState} (hp : p ∈ log) : cap u ≠ cap p.2 :=
    fun e => fresh (Or.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,e.symm⟩)))
  constructor
  · intro a ha b hb same
    rcases List.mem_cons.mp ha with rfl|ha <;> rcases List.mem_cons.mp hb with rfl|hb
    · rfl
    · exact False.elim (hd hb same)
    · exact False.elim (hd ha same.symm)
    · exact ok.digest _ ha _ hb same
  · intro a ha b hb same
    rcases List.mem_cons.mp ha with rfl|ha <;> rcases List.mem_cons.mp hb with rfl|hb
    · rfl
    · exact False.elim (hc hb same)
    · exact False.elim (hc ha same.symm)
    · exact ok.capacity _ ha _ hb same
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact fun eq => fresh (Or.inr (List.mem_cons.mpr (Or.inl eq)))
    · exact ok.origin _ ha



private theorem digest_mass (v : Common.DigestBytes) :
    (∑ u : KeccakState, Rom.ind (out u = v)) / Fintype.card KeccakState = (2:ℝ≥0∞)⁻¹^256 := by
  let e := LeanVM.Rpm.stateEquiv.trans (Equiv.prodAssoc Common.DigestBytes Common.KRest Common.KCap)
  have size := Rom.sum_fst_div e fun d => Rom.ind (d = v)
  change (∑ u : KeccakState, Rom.ind (out u = v)) / Fintype.card KeccakState = _ at size
  rw [size,Fintype.sum_eq_single v (fun _ ne => Rom.ind_of_not ne),Rom.ind_of rfl,
    Common.card_vector_uInt8, show (256 : Nat) = 2^8 by decide, ←pow_mul, Nat.cast_pow, Nat.cast_ofNat,one_div,ENNReal.inv_pow]
  rfl

private theorem cap_mass (c : Common.KCap) :
    (∑ u : KeccakState, Rom.ind (cap u = c)) / Fintype.card KeccakState = (2:ℝ≥0∞)⁻¹^512 := by
  have size := Rom.sum_snd_div LeanVM.Rpm.stateEquiv fun s => Rom.ind (s = c)
  change (∑ u : KeccakState, Rom.ind (cap u = c)) / Fintype.card KeccakState = _ at size
  rw [size,Fintype.sum_eq_single c (fun _ ne => Rom.ind_of_not ne),Rom.ind_of rfl,
    Common.card_kCap, Nat.cast_pow, Nat.cast_ofNat,one_div,ENNReal.inv_pow]

private theorem list_mass {β : Type} (L : List β) (f : KeccakState → β) (b : ℝ≥0∞)
    (one : ∀ v, (∑ u : KeccakState, Rom.ind (f u = v)) / Fintype.card KeccakState ≤ b) :
    (∑ u : KeccakState, Rom.ind (f u ∈ L)) / Fintype.card KeccakState ≤ (L.length:ℝ≥0∞)*b := by
  have pt (u) : Rom.ind (f u ∈ L) ≤ (L.map (fun v => Rom.ind (f u = v))).sum := by
    exact (Rom.ind_mono (q:=∃ v ∈ L, f u = v) (fun h => ⟨_,h,rfl⟩)).trans (Rom.ind_exists_le L _)
  apply (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ => pt u) _).trans
  rw [Rom.sum_list_sum_comm,div_eq_mul_inv,←List.sum_map_mul_right]
  simpa only [←div_eq_mul_inv] using Rom.list_sum_le L (fun v => (∑ u : KeccakState, Rom.ind (f u=v)) / Fintype.card KeccakState) b (fun v _ => one v)


noncomputable def charge (n : Nat) : ℝ≥0∞ :=
  (n:ℝ≥0∞)*(2:ℝ≥0∞)⁻¹^256 + ((n+1:Nat):ℝ≥0∞)*(2:ℝ≥0∞)⁻¹^512

private theorem next_mass (log : Edges) :
    (∑ u : KeccakState, Rom.ind (collision log u)) / Fintype.card KeccakState ≤ charge log.length := by
  let ds := log.map (fun p => out p.2)
  let cs := Common.KState.zero.2 :: log.map (fun p => cap p.2)
  have pt (u) : Rom.ind (collision log u) ≤ Rom.ind (out u ∈ ds) + Rom.ind (cap u ∈ cs) := by
    by_cases h : collision log u
    · rcases h with left|right
      · rw [Rom.ind_of left]; exact (Rom.ind_le_one _).trans le_self_add
      · rw [Rom.ind_of right]; exact (Rom.ind_le_one _).trans le_add_self
    · rw [Rom.ind_of_not h]; exact zero_le
  apply (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ => pt u) _).trans
  rw [Finset.sum_add_distrib,ENNReal.add_div]
  simpa only [ds,cs,charge,List.length_map,List.length_cons] using
    add_le_add (list_mass ds out _ (fun d => (digest_mass d).le)) (list_mass cs cap _ (fun c => (cap_mass c).le))

private theorem fresh_risk (live : Edges) (x : KeccakState) {H : Nat}
    (fresh : Common.forwardLookup live x = none) (hlen : live.length ≤ H) (room : H < population KeccakState) :
    (∑ u, forwardMass live x u * Rom.ind (collision live u)) ≤ correction KeccakState H * charge H := by
  apply (dominated live x fresh hlen room _).trans
  apply mul_le_mul_of_nonneg_left _ zero_le
  apply (next_mass live).trans
  unfold charge
  gcongr

open RootQueries
theorem chance {α : Type} (A : OracleComp Forward α)
    (N H : Nat) (budget : IsTotalQueryBound A N) (live : Edges) (ok : Safe live)
    (len : live.length + N ≤ H) (room : H < population KeccakState) :
    mean ((simulateQ (spec:=Forward) perm A).run live) (fun p => Rom.ind (¬ Safe p.2)) ≤
      (N:ℝ≥0∞) * (correction KeccakState H * charge H) := by
  let c := correction KeccakState H * charge H
  let pay := fun p : α × Edges => Rom.ind (¬ Safe p.2)
  change mean _ pay ≤ (N:ℝ≥0∞)*c
  induction A using OracleComp.inductionOn generalizing N live with
  | pure a =>
    simp [pay,mean_ret,Rom.ind_of_not (not_not_intro ok)]
  | query_bind x k ih =>
    rw [isTotalQueryBound_query_bind_iff] at budget
    obtain ⟨n,rfl⟩ : ∃ n, N = n+1 := ⟨N-1,by omega⟩
    have bnd (u) : IsTotalQueryBound (k u) n := by simpa using budget.2 u
    have qsim : simulateQ (spec:=Forward) perm (liftM (OracleSpec.query (spec:=Forward) x) : OracleComp Forward KeccakState) = perm x := by simp [OracleSpec.query]
    simp only [simulateQ_bind,qsim,StateT.run_bind]
    cases hit : Common.forwardLookup live x with
    | some u =>
      have same : (perm x).run live = pure (u,live) := by
        simp [perm,Common.lazyRandomPermutation,StateT.run,StateT.mk,hit]
      rw [same,pure_bind]
      exact (ih u n (bnd u) live ok (by omega)).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) zero_le)
    | none =>
      rw [mean_seq,fresh_mean live x hit]
      calc
        _ ≤ ∑ u, forwardMass live x u * (Rom.ind (collision live u) + (n:ℝ≥0∞)*c) := by
          apply Finset.sum_le_sum
          intro u _
          apply mul_le_mul_of_nonneg_left _ zero_le
          by_cases h : collision live u
          · rw [Rom.ind_of h]
            exact (mean_cap _ pay 1 (fun _ => Rom.ind_le_one _)).trans le_self_add
          · rw [Rom.ind_of_not h,zero_add]
            exact ih u n (bnd u) _ (push ok x u h) (by simp; omega)
        _ = (∑ u, forwardMass live x u * Rom.ind (collision live u)) + (n:ℝ≥0∞)*c := by
          simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,normalized,one_mul]
        _ ≤ c + (n:ℝ≥0∞)*c := add_le_add (fresh_risk live x hit (by omega) room) le_rfl
        _ = _ := by push_cast; ring

end AnnexC.GkrTransfer.Pow.RootSeparation
