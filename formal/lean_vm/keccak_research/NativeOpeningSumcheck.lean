import OpeningSumcheck
import LeanVM.Protocol.Keccak.Gkr

namespace AnnexC.NativeOpeningSumcheck

open AnnexC.OpeningSumcheck LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete

/-- The round family switches at four instance bits, before the six slot bits.
Both upstream families evaluate to the same value at the boundary. -/
noncomputable def target (P : Nat) (col : Nat → K) (c : KeccakClaim) (p : List E) : E :=
  if p.length ≤ 4 then Fl P col c p else Fs P col c (p.take 4) (p.drop 4)

private theorem at_slots (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (p : List E) (hp : 4 ≤ p.length) :
    target P col c p = Fs P col c (p.take 4) (p.drop 4) := by
  by_cases h : p.length ≤ 4
  · have len : p.length=4 := by omega
    simp only [target,ite_eq_left h,List.take_of_length_le h,List.drop_eq_nil_of_le h,
      Fs_nil P col c hc len,Fl,cubeSum_full _ len]
  · simp only [target,ite_eq_right h]

private theorem family (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (p : List E) (small : p.length < 10) :
    ∃ H : Polynomial E, H.natDegree ≤ 2 ∧ H.eval 0 + H.eval 1 = target P col c p ∧
      ∀ r, H.eval r = target P col c (p++[r]) := by
  by_cases low : p.length < 4
  · obtain ⟨⟨H,hd,ev⟩,sp⟩ := Fl_plainFamily P (fun _ : Unit => col) c () p low
    have next (r : E) : target P col c (p++[r]) = Fl P col c (p++[r]) := by
      unfold target
      exact ite_eq_left (by simp; omega)
    refine ⟨H,hd,?_,fun r => (ev r).symm.trans (next r).symm⟩
    rw [← ev 0,← ev 1,← sp,target,ite_eq_left (by omega)]
  · have hp : 4 ≤ p.length := by omega
    obtain ⟨⟨H,hd,ev⟩,sp⟩ := Fs_plainFamily P (fun _ : Unit => col) c (p.take 4) () (p.drop 4)
      (by simp; omega)
    have next (r : E) : target P col c (p++[r]) = Fs P col c (p.take 4) ((p.drop 4)++[r]) := by
      rw [at_slots P col c hc _ (by simp; omega),List.take_append_of_le_length hp,List.drop_append_of_le_length hp]
    exact ⟨H,hd,by rw [← ev 0,← ev 1,← sp,at_slots P col c hc p hp],
      fun r => (ev r).symm.trans (next r).symm⟩

theorem target_split (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (p : List E) (hp : p.length<10) :
    target P col c p = target P col c (p++[0]) + target P col c (p++[1]) := by
  obtain ⟨H,_,split,atPoint⟩ := family P col c hc p hp
  rw [← atPoint,← atPoint,split]

noncomputable def scale (c : KeccakClaim) (p : List E) : E := multilinearEval c.mu (p.take 4)

noncomputable def row (P : Nat) (c : KeccakClaim) (p : List E) : List E :=
  (foldAll (p.drop 4) (keccakSlotWeights (P+4) c 0 keccakSegments)).headD []

open scoped Classical in
noncomputable def accepted (P : Nat) (col : Nat → K) (c : KeccakClaim) (slices : List E → List E)
    (tape rest : List E → List (Option E)) (p : List E) (v : E) : ℚ :=
  if AnnexCTranscript.decodeOpening (scale c p) (row P c p) v (tape p) = some (slices p,rest p) ∧
      slicesTrue (P+4) col (p.take 4 ++ c.point.take P ++ p.drop 4) (slices p) then 1 else 0

/-- The honest polynomials and terminal predicate here come from the pinned
verifier's two input-opening families and the native bit-slices of one fixed
column. No honesty hypothesis about a family of abstract polynomials remains. -/
theorem native_bound (P : Nat) (col : Nat → K) (c : KeccakClaim) (hc : ClaimShape P c)
    (message : List E → E → E × E) (slices : List E → List E) (tape rest : List E → List (Option E))
    (bad : ¬ ClaimTrue (statesAt (P+4) col 12) P c) :
    average message (accepted P col c slices tape rest) 10 [] c.value ≤ (20 : ℚ)/2^128 := by
  classical
  let T := target P col c
  let H := fun p : List E => if hp : p.length < 10 then (family P col c hc p hp).choose else 0
  have honest (p : List E) (hp : p.length < 10) :
      (H p).natDegree ≤ 2 ∧ (H p).eval 0 + (H p).eval 1 = T p ∧ ∀ r, (H p).eval r = T (p++[r]) := by
    simpa only [H,dite_eq_left hp,T] using (family P col c hc p hp).choose_spec
  have init : c.value ≠ T [] := by simpa only [T,target,List.length_nil,ite_eq_left (by decide : 0 ≤ 4),Fl_nil,ClaimTrue] using bad
  have worst := input_opening_bound message T (scale c) (row P c) slices tape rest H c.value init honest
  calc average message (accepted P col c slices tape rest) 10 [] c.value ≤
        average message (payoff T (scale c) (row P c) slices tape rest) 10 [] c.value := by
          apply average_mono_at _ _ _ _ _ _ 10 rfl
          intro p v len
          unfold accepted
          split
          · rename_i ok
            have low : (p.take 4).length = 4 := by simp [len]
            have slot : (p.drop 4).length = 6 := by simp [len]
            have rowEq := final_in P col c hc low slot
              (scale c p * AnnexCTranscript.dot (row P c p) (slices p)) ok.2 rfl
            have eq : scale c p * AnnexCTranscript.dot (row P c p) (slices p) = T p :=
              rowEq.trans (at_slots P col c hc p (by omega)).symm
            unfold payoff
            rw [ite_eq_left ⟨ok.1,eq⟩]
          · unfold payoff
            split <;> norm_num
       _ ≤ _ := by simpa only [card_E,Nat.cast_pow,Nat.cast_ofNat] using worst

end AnnexC.NativeOpeningSumcheck
