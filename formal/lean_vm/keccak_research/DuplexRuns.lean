import DuplexPrimitives

/-! Connect successful executions of the pinned monadic verifier to scalar
transcript counts. Rows and commitments are outside the scalar meter;
the native Keccak program's successful histories contain neither. -/
namespace AnnexC.NativeDuplexCount
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash

private def agrees (m : Meter) (t : VerifierProgramState) (total available : Nat) : Prop :=
  m.pending = t.sponge.pending.length ∧ m.saved = t.sponge.ground.isSome ∧
  m.calls = total ∧ m.words+t.stream.length = available

/-- Successful compiled runs have a history. Whenever that history consists of
scalar transcript operations, the meter agrees with the actual final state,
permutation calls and number of words consumed. -/
theorem counted_history {α : Type} (perm : KeccakState → KeccakState) (p : VerifierProgram α)
    (s : VerifierProgramState) (c w : Nat) {a : α} {t : VerifierProgramState} {total : Nat}
    (ret : (Compile.run (counted perm) p s).run c = (some (a,t),total)) :
    ∃ h, p.after h = some (.ret a) ∧ ∀ m,
      (h.map Ev.op).foldlM step (mark s.sponge c w) = some m →
        agrees m t total (w+s.stream.length) := by
  induction p generalizing s c w with
  | ret b =>
    change (some (b,s),c) = (some (a,t),total) at ret
    obtain ⟨rfl,rfl,rfl⟩ := (by simpa only [Prod.mk.injEq, Option.some.injEq,
      and_assoc] using ret : b = a ∧ s = t ∧ c = total)
    refine ⟨[],rfl,?_⟩
    intro m hm
    change some (mark _ _ _) = some m at hm
    cases hm
    exact ⟨rfl,rfl,rfl,rfl⟩
  | fail =>
    change (none,c) = (some (a,t),total) at ret
    cases ret
  | read k ih =>
    rw [Compile.run] at ret
    split at ret
    · rename_i x xs hs fresh
      let rr := (Compile.absorb (counted perm) s.sponge x dsObserve).run c
      change ((Compile.run (counted perm) (k x) {s with sponge:=rr.1,stream:=xs}).run rr.2) = _ at ret
      obtain ⟨h,hh,hm⟩ := ih x _ _ (w+1) ret
      refine ⟨.read x :: h,hh,?_⟩
      intro m hfold
      simp only [List.map_cons,Ev.op,List.foldlM_cons,observe_native perm s.sponge x dsObserve c w fresh,
        bind,Option.bind_some] at hfold
      have hres := hm m hfold
      simpa only [hs,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using hres
    · change (none,c) = (some (a,t),total) at ret
      cases ret
  | sample k ih =>
    let rr := (squeeze (counted perm) s.sponge).run c
    change (Compile.run (counted perm) (k rr.1.1) {s with sponge:=rr.1.2}).run rr.2 = _ at ret
    obtain ⟨h,hh,hm⟩ := ih rr.1.1 _ _ w ret
    refine ⟨.sample rr.1.1 :: h,hh,?_⟩
    intro m hfold
    simp only [List.map_cons,Ev.op,List.foldlM_cons,sample_native perm s.sponge c w,
      bind,Option.bind_some] at hfold
    exact hm m hfold
  | grind bits k ih =>
    rw [Compile.run] at ret
    split at ret
    · rename_i x xs hs fresh
      let rr := (absorbNonce (counted perm) s.sponge x).run c
      change (if powOk bits rr.1.1 then Compile.run (counted perm) k
        {s with sponge := rr.1.2, stream := xs} else pure none).run rr.2 = _ at ret
      split at ret
      · obtain ⟨h,hh,hm⟩ := ih _ _ (w+1) ret
        refine ⟨.grind bits :: h,by simpa [VerifierProgram.after] using hh,?_⟩
        intro m hfold
        simp only [List.map_cons,Ev.op,List.foldlM_cons,nonce_native perm s.sponge x bits c w fresh,
          bind,Option.bind_some] at hfold
        have hres := hm m hfold
        simpa only [hs,List.length_cons,Nat.add_assoc,Nat.add_comm 1] using hres
      · cases ret
    · change (none,c) = (some (a,t),total) at ret
      cases ret
  | commit ht wd k ih =>
    rw [Compile.run] at ret
    split at ret
    · rename_i x y xs hs fresh
      let r := (Compile.absorb (counted perm) s.sponge x dsObserve).run c
      let u := (Compile.absorb (counted perm) r.1 y dsObserve).run r.2
      change (Compile.run (counted perm) k {s with sponge := u.1, stream := xs, roots := s.roots ++ [(digestFromHalves (x,y),ht,wd)]}).run u.2 = _ at ret
      obtain ⟨h,hh,_⟩ := ih _ _ w ret
      refine ⟨.commit ht wd (fun _ => []) :: h,by simpa [VerifierProgram.after] using hh,?_⟩
      intro m hfold
      change none = some m at hfold
      cases hfold
    · change (none,c) = (some (a,t),total) at ret
      cases ret
  | query i ps k ih =>
    rw [Compile.run] at ret
    split at ret
    · rename_i root ht wd phase rest hroot hopen
      let rr := (openPhase (counted perm) root ht wd ps phase).run c
      change (match rr.1 with
        | some rows => Compile.run (counted perm) (k rows) {s with openings := rest}
        | none => pure none).run rr.2 = _ at ret
      split at ret
      · rename_i rows _
        obtain ⟨h,hh,_⟩ := ih rows _ _ w ret
        refine ⟨.query rows :: h,hh,?_⟩
        intro m hfold
        change none = some m at hfold
        cases hfold
      · cases ret
    · change (none,c) = (some (a,t),total) at ret
      cases ret

end AnnexC.NativeDuplexCount
