import NativeBytes

namespace AnnexC.ConsumedRows
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakGkr
open B_40a6882ca36d74527677f309b2d217b48d658d50bcc7a0076bcfb2e21ff53290.Keccak256Pad
open B_63b995bac3fdf6b5d5277fe397324cba5814f283c1537d34f9bca78f54166145.AnnexC.PaddedRows

private def inputState (s : KeccakState) (b : List UInt8) : KeccakState :=
  KeccakHash.absorbBlockWith (m := Id) id s b

private theorem load {s : KeccakState} {b : List UInt8} (len : b.length = 136) :
    xorBlock s.toList b = (inputState s b).toList := NativeBytes.xor_eq _ _ len

private theorem final_size (t : List UInt8) (ht : t.length < 136) : (padBlock t 1).length = 136 := by
  simp [padBlock,xorAt]
  omega

private theorem replay_blocks {ι : Type} (rows : ι → Trace.Row) (bs : List (List UInt8))
    (t : List UInt8) (s out : KeccakState) (keys : List ι)
    (ht : t.length < 136) (hb : ∀ b ∈ bs, b.length = 136)
    (ok : (KeccakHash.absorbWith Trace.readRow bs.length s (bs.flatten ++ t)).run (keys.map rows) =
      some (out,[])) :
    ∃ tr : List (List UInt8 × ι), tr.map Prod.fst = bs ++ [padBlock t 1] ∧ tr.map Prod.snd = keys ∧
      readRows (fun i => (rows i).1.toList) (fun i => (rows i).2.toList) tr s.toList = some out.toList := by
  induction bs generalizing s keys with
  | nil =>
    simp only [List.flatten_nil,List.nil_append,List.length_nil,KeccakHash.absorbWith] at ok
    change Trace.readRow (inputState s (KeccakHash.padBlock t)) (keys.map rows) = some (out,[]) at ok
    rw [←NativeBytes.padding] at ok
    cases keys with
    | nil => cases ok
    | cons k ks =>
      simp only [List.map_cons,Trace.readRow] at ok
      split at ok
      · rename_i e
        have pair := Prod.mk.inj (Option.some.inj ok)
        have tail : ks = [] := List.map_eq_nil_iff.mp pair.2
        subst ks
        refine ⟨[(padBlock t 1,k)],rfl,rfl,?_⟩
        simp [readRows,load (final_size _ ht),e,pair.1]
      · cases ok
  | cons b bs ih =>
    have len : b.length = 136 := hb _ (List.mem_cons_self ..)
    have take : (b ++ (bs.flatten ++ t)).take KeccakHash.rate = b := by
      change (b ++ _).take 136 = b
      rw [←len,List.take_left]
    have drop : (b ++ (bs.flatten ++ t)).drop KeccakHash.rate = bs.flatten ++ t := by
      change (b ++ _).drop 136 = _
      rw [←len,List.drop_left]
    simp only [List.flatten_cons,List.append_assoc,List.length_cons,KeccakHash.absorbWith,take,drop] at ok
    change (Trace.readRow (inputState s b) (keys.map rows)).bind
      (fun z => KeccakHash.absorbWith Trace.readRow bs.length z.1 (bs.flatten ++ t) z.2) = some (out,[]) at ok
    cases keys with
    | nil => cases ok
    | cons k ks =>
      simp only [List.map_cons,Trace.readRow] at ok
      split at ok
      · rename_i e
        obtain ⟨tr,hb',hk',read'⟩ := ih (rows k).2 ks (fun b h => hb b (List.mem_cons_of_mem _ h)) ok
        refine ⟨(b,k)::tr,by simp [hb'],by simp [hk'],?_⟩
        simpa [readRows,List.foldlM_cons,load len,e] using read'
      · cases ok

/-- The selected portable trace is reconstructed from calls to the actual sponge.
Its row identities and final digest are the identities and digest returned by replay. -/
theorem witness {ι : Type} (rows : ι → Trace.Row) (keys : List ι)
    (msg : List UInt8) (digest : Digest256)
    (ok : Trace.replay msg (keys.map rows) = some digest) :
    ∃ (tr : List (List UInt8 × ι)) (st : KeccakState),
      tr.map Prod.fst = blocks msg ++ [padBlock (tail msg) 1] ∧ tr.map Prod.snd = keys ∧
      readRows (fun i => (rows i).1.toList) (fun i => (rows i).2.toList)
        tr (List.replicate 25 0) = some st.toList ∧ squeeze st.toList = KeccakHash.digestBytes digest := by
  simp only [Trace.replay, KeccakHash.keccak256With, StateT.run, bind, StateT.bind, pure, StateT.pure] at ok
  cases hr : (KeccakHash.absorbWith Trace.readRow (msg.length / KeccakHash.rate) (Vector.replicate 25 0) msg)
      (keys.map rows) with
  | none => simp [hr] at ok
  | some pair =>
    obtain ⟨st,rest⟩ := pair
    cases rest with
    | cons r rs => simp [hr] at ok
    | nil =>
      simp [hr] at ok
      obtain ⟨tr,parts,ids,success⟩ := replay_blocks rows (blocks msg) (tail msg)
        (Vector.replicate 25 0) st keys (by rw [tail_length]; omega) (blocks_len msg)
        (by simpa only [blocks_length,split,StateT.run,KeccakHash.rate] using hr)
      refine ⟨tr,st,parts,ids,by simpa only [Vector.toList_replicate] using success,?_⟩
      rw [NativeBytes.squeeze_state]
      exact congrArg KeccakHash.digestBytes (Vector.toArray_inj.mp ok)

/-- Input cells come from the original candidate’s first segment, and output
cells come from the native last twelve rounds on its committed middle state. -/
def row (h : Nat) (col : Nat → K) (i : Fin (2^h)) : Trace.Row :=
  (inState h col 0 i, roundsFrom 12 12 (inState h col 1 i))

/-- A digest differing from the deployed digest on a completed native replay
has a consumed lane detected on at least this many tuples of native challenges. -/
theorem any_wrong_replay (h : Nat) (col : Nat → K) (path : List (Fin (2^h))) (msg : List UInt8)
    (digest : Digest256) (ok : Trace.replay msg (path.map (row h col)) = some digest)
    (wrong : digest ≠ KeccakHash.keccak256 msg) :
    ∃ (i : Fin (2^h)) (l : Fin 25), i ∈ path ∧ NativeMiddle.middleTable h col l i ≠ 0 ∧
      (2^128-1 : Nat)^h ≤ NativeMiddle.detected (Finset.univ : Finset E).toList
        (NativeMiddle.middleTable h col l) h [] := by
  obtain ⟨tr,st,parts,ids,read,encoded⟩ := witness (row h col) path msg digest ok
  have wrongBytes : squeeze st.toList ≠ specHash keccakF 1 msg := by
    rw [encoded,NativeBytes.digest_bytes]
    exact fun eq => wrong (KeccakHash.digestBytes_injective eq)
  obtain ⟨br,l,mem,ne,bound⟩ := NativeMiddle.all_challenges h col msg tr st.toList parts read wrongBytes
  exact ⟨br.2,l,ids ▸ List.mem_map.mpr ⟨br,mem,rfl⟩,ne,bound⟩

end AnnexC.ConsumedRows
