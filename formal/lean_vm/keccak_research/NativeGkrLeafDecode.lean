import NativeGkrFinalWord

namespace AnnexC.GkrTransfer.Pow.LeafDecode
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

private theorem words {a b : List UInt64} (length : a.length = b.length)
    (bytes : a.flatMap wordBytes = b.flatMap wordBytes) : a = b := by
  have ha := Wire.lanes_flatMap_wordBytes [] a
  have hb := Wire.lanes_flatMap_wordBytes [] b
  rw [length,bytes] at ha
  exact ha.symm.trans hb

private theorem digest {a b : Digest256} (eq : digestBytes a = digestBytes b) : a=b := by
  have h := words (a:=a.toList) (b:=b.toList) (by simp) eq
  exact Vector.toList_inj.mp h

private theorem node {n n' s s' : Digest256} {q : Nat}
    (h : Rom.nodeInput n s q = Rom.nodeInput n' s' q) : n=n' := by
  unfold Rom.nodeInput at h
  split at h
  · exact digest (List.append_inj h (by simp [digestBytes_length])).1
  · exact digest (List.append_inj h (by simp [digestBytes_length])).2

private theorem climb {H : Bytes → Option Digest256} (inj : Rom.AnswersInj H) {r : Digest256} :
    ∀ (ps qs : List Digest256) (a b : Digest256) (q : Nat), ps.length=qs.length →
      climbWithHash (m:=Option) H a q ps = some r → climbWithHash (m:=Option) H b q qs = some r → a=b
  | [],[],a,b,q,_,h,h' => (Option.some.inj h).trans (Option.some.inj h').symm
  | s::ss,t::ts,a,b,q,len,ha,hb => by
    rw [Rom.climb_cons,Option.bind_eq_some_iff] at ha hb
    obtain ⟨p,hp,tail⟩ := ha
    obtain ⟨p',hp',tail'⟩ := hb
    obtain rfl := climb inj ss ts p p' (q/2) (by simpa using len) tail tail'
    exact node (inj _ _ _ hp hp')

private theorem rows {H : Bytes → Option Digest256} (inj : Rom.AnswersInj H) {r : Digest256}
    {ht w q : Nat} {o u : Opening} (a : openOneWithHash (m:=Option) H r ht w q o = some true)
    (b : openOneWithHash (m:=Option) H r ht w q u = some true) : o.leaf=u.leaf := by
  obtain ⟨lw,lp,d,seen,path⟩ := (Rom.openOne_eq_some_true_iff ..).mp a
  obtain ⟨lw',lp',d',seen',path'⟩ := (Rom.openOne_eq_some_true_iff ..).mp b
  obtain rfl := climb inj _ _ _ _ q (lp.trans lp'.symm) path path'
  have enc := inj _ _ _ seen seen'
  have hs : (o.leaf.map K.lane).flatMap wordBytes = (u.leaf.map K.lane).flatMap wordBytes := by
    rw [List.flatMap_map,List.flatMap_map]
    have defn : (fun a : K => wordBytes a.lane) = K.toBytes := rfl
    simpa only [Function.comp_def,defn] using enc
  have eq := words (by simpa only [List.length_map] using lw.trans lw'.symm) hs
  exact (List.map_injective_iff.mpr K.lane_injective) eq

/-- The pinned extractor with leaf serialization decoded by the wire library. -/
theorem row {H : Bytes → Option Digest256} (inj : Rom.AnswersInj H) {r : Digest256}
    {ht w q : Nat} {o : Opening} (h : openOneWithHash (m:=Option) H r ht w q o = some true) :
    Rom.extract H r ht w (q % 2^ht) = o.leaf := by
  have hm := Rom.openOne_mod h
  unfold Rom.extract Rom.pickLeaf
  split
  · rename_i hex
    exact rows inj (Classical.choose_spec hex) hm
  · rename_i hex
    exact False.elim (hex ⟨o,hm⟩)

end AnnexC.GkrTransfer.Pow.LeafDecode
