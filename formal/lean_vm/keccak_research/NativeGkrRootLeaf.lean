import NativeGkrLeafDecode

namespace AnnexC.GkrTransfer.Pow.RootLeaf
open Common
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private abbrev PartialPerm := Common.KState → Option Common.KState

/-- Conditions on the individual recorded permutation answers. Digest equality
identifies an edge. Outputs have distinct capacities unless equal, and do
not use the initial capacity. -/
structure Separated (F : PartialPerm) : Prop where
  digest : ∀ {x y u v}, F x = some u → F y = some v → u.1.1 = v.1.1 → x = y ∧ u = v
  cap : ∀ {x y u v}, F x = some u → F y = some v → u.2 = v.2 → u = v
  origin : ∀ {x u}, F x = some u → u.2 ≠ Common.KState.zero.2

private inductive Walk (F : PartialPerm) : List KBlock → Common.KState → Prop where
  | start : Walk F [] KState.zero
  | step {bs s b t} : Walk F bs s → F (absorb s b) = some t → Walk F (bs++[b]) t

private theorem unique {F : PartialPerm} (good : Separated F) {xs ys s t}
    (a : Walk F xs s) (b : Walk F ys t) (cap : s.2 = t.2) : xs = ys ∧ s = t := by
  induction a generalizing ys t with
  | start =>
    cases b with
    | start => exact ⟨rfl,rfl⟩
    | step prior hit => exact False.elim (good.origin hit cap.symm)
  | @step xs s u last pre hit ih =>
    cases b with
    | start => exact False.elim (good.origin hit cap)
    | @step ys t v fin prev seen =>
      have ends := good.cap hit seen cap
      have inputs := (good.digest hit seen (congrArg (fun z : Common.KState => z.1.1) ends)).1
      have c := congrArg (fun z : Common.KState => z.2) inputs
      change s.2 = t.2 at c
      obtain ⟨rfl,rfl⟩ := ih prev c
      obtain rfl := Common.absorb_injective s inputs
      exact ⟨rfl,ends⟩

private theorem append_walk {F : PartialPerm} (bs : List KBlock) {initial : List KBlock}
    {s t : Common.KState} (first : Walk F initial s) (run : absorbAll F s bs = some t) : Walk F (initial++bs) t := by
  induction bs generalizing initial s with
  | nil =>
    change some s = some t at run
    obtain rfl := Option.some.inj run
    simpa using first
  | cons b bs ih =>
    rw [absorbAll_cons] at run
    obtain ⟨v,seen,tail⟩ := Option.bind_eq_some_iff.mp run
    simpa only [List.append_assoc,List.singleton_append] using ih (first.step seen) tail

private theorem output {F : PartialPerm} {bs t} (a : Walk F bs t) (ne : bs ≠ []) : ∃ x, F x = some t := by
  cases a with
  | start => exact False.elim (ne rfl)
  | step _ seen => exact ⟨_,seen⟩

theorem hash_injective {F : PartialPerm} (good : Separated F) {m n : List UInt8} {d : Common.DigestBytes}
    (hm : Common.keccak256With F m = some d) (hn : Common.keccak256With F n = some d) : m = n := by
  change (absorbAll F KState.zero (keccakPad m)).map (fun s => s.1.1) = some d at hm
  change (absorbAll F KState.zero (keccakPad n)).map (fun s => s.1.1) = some d at hn
  obtain ⟨s,hs,es⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨t,ht,et⟩ := Option.map_eq_some_iff.mp hn
  have as : Walk F (keccakPad m) s := append_walk _ Walk.start hs
  have atn : Walk F (keccakPad n) t := append_walk _ Walk.start ht
  obtain ⟨x,hx⟩ := output as (keccakPad_ne_nil _)
  obtain ⟨y,hy⟩ := output atn (keccakPad_ne_nil _)
  have last := (good.digest hx hy (es.trans et.symm)).2
  have blocks := (unique good as atn (congrArg (fun z : Common.KState => z.2) last)).1
  have msg := congrArg keccakUnpad blocks
  simpa only [keccakUnpad_keccakPad,Option.some.injEq] using msg

open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod

/-- The actual cached forward oracle expressed on the pinned sponge's byte states. -/
def bytes (log : Edges) : Common.KState → Option Common.KState := fun x =>
  (Common.forwardLookup log (LeanVM.Rpm.KState.ofRpm x)).map LeanVM.KState.toRpm

private theorem cached (log : Edges) : LeanVM.Rpm.lanePerm (bytes log) = Common.forwardLookup log := by
  funext x
  simp only [LeanVM.Rpm.lanePerm,bytes,LeanVM.Rpm.ofRpm_toRpm]
  cases h : Common.forwardLookup log x with
  | none => rfl
  | some y => exact congrArg some (LeanVM.Rpm.ofRpm_toRpm y)

/-- Every distinct byte string hashable from this log has a distinct digest,
provided its recorded permutation answers satisfy the explicit separation test. -/
theorem native_hash (log : Edges) (good : Separated (bytes log)) : Rom.AnswersInj (RootWord.hashAt log) := by
  intro m n d hm hn
  rw [RootWord.hashAt,← cached log,LeanVM.Rpm.keccak256With_rpm] at hm hn
  obtain ⟨ds,hs,es⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨dt,ht,et⟩ := Option.map_eq_some_iff.mp hn
  have eq : ds = dt := LeanVM.Rpm.digestEquiv.symm.injective (es.trans et.symm)
  exact hash_injective good (hs.trans (congrArg some eq)) ht

/-- A verified opening for the original root names the very row extracted
from the commitment-time log when the word stayed fixed. -/
theorem bound_leaf (old final : Edges) (root : Digest256) (ht w pos : Nat) (o : Opening)
    (good : Separated (bytes final))
    (stable : Rom.extract (RootWord.hashAt old) root ht w = Rom.extract (RootWord.hashAt final) root ht w)
    (opened : openOneWithHash (m:=Option) (RootWord.hashAt final) root ht w pos o = some true) :
    Rom.extract (RootWord.hashAt old) root ht w (pos % 2^ht) = o.leaf := by
  rw [stable]
  exact LeafDecode.row (native_hash final good) opened

end AnnexC.GkrTransfer.Pow.RootLeaf
