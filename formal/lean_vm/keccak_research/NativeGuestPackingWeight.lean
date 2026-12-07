import NativePackingWeight
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.KeccakGkr.LayerBody264
import LeanVM.Guest.B1.KeccakGkr.LayerBody265
import LeanVM.Guest.B1.KeccakGkr.InterfaceP
import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«keccak_layer__L»

/-! Recursive guest binding at leanEthereum/leanVM@d3228718029c792de015f75f469624ba2ac8f080.
The generated functions have the bodies certified by LayerBody264 and LayerBody265.
LayerRmfe already proves what the factored block stores. Here that result is connected
to the nonvanishing theorem on the actual output pointer of every successful call. -/
namespace AnnexC.GuestPackingWeight

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.VerifySub AnnexC.PackedEvaluation

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def beforeWeights (first : Nat) : List Stmt :=
  headT first ++ prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first) ++
    checkT (accL first) ++ sqT first

private theorem reachesWeights (first : Nat) (hf : first < 2)
    {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {ret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (layerT first) next ret) :
    ∃ k : Prop, Stmt.HoldsList C rd σ (rmfeBlockT (layOff first)) k ret := by
  have nr : Stmt.noRetList (beforeWeights first) = true := by
    interval_cases first <;> decide +kernel
  obtain ⟨rest, splitAtWeights⟩ :
      ∃ rest, layerT first = beforeWeights first ++ (rmfeBlockT (layOff first) ++ rest) := by
    unfold layerT beforeWeights
    simp only [List.append_assoc]
    exact ⟨_, rfl⟩
  rw [splitAtWeights, holdsList_append] at h
  have afterPrefix := ((holdsList_noRet _ nr _ _).mp h).2
  rw [holdsList_append] at afterPrefix
  exact ⟨_, afterPrefix⟩

/-- Content of the next claim record, including the unique signed inverse of its
weight. The load at offset one is unique by the reader's memory semantics. -/
def OutputWeights (rd : Reader) (out : E) : Prop :=
  ∃ s : E,
    (∀ i < 16, LoadHolds rd out (6+i) ((keccakInstanceWeights s).getD i 0)) ∧
    LoadHolds rd out 1 (sumE (keccakInstanceWeights s)) ∧
    (∀ k, LoadHolds rd out 1 k →
      k ≠ 0 ∧ ∃! inv : Wires, canonical inv ∧ mulWords (encode k) inv = encode 1)

private theorem fromBody {first : Nat} (hf : first < 2) {id : FnId} {fn : Fn}
    (lookup : coreProgram.find? id = some fn) (body : fn.body = layerT first)
    (param : ∀ σ : Val, (fn.params.map σ).getD 12 0 = σ (.n (valf% «keccak_layer» "out")))
    {rd : Reader} {args rets : List E} (run : coreProgram.Rel rd id args rets) :
    OutputWeights rd (args.getD 12 0) := by
  obtain ⟨σ, params, h⟩ := (rel_iff_sem lookup args rets).mp run
  rw [body] at h
  obtain ⟨_, block⟩ := reachesWeights first hf h
  have off : LayOff (layOff first) := by
    interval_cases first
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨weights, total⟩ := rmfeBlock_holds off block
  rw [← params, param]
  refine ⟨_, weights, total, ?_⟩
  intro k load
  rw [loadHolds_unique load total]
  exact ⟨NativePackingWeight.weight_sum_ne_zero _, NativePackingWeight.unique_signed_inverse _⟩

/-- The two generated recursive verifier layer functions both publish an invertible
packing weight if the call succeeds, for any reader and incoming arguments. -/
theorem successful_layer {first : Nat} (hf : first < 2) {rd : Reader} {args rets : List E}
    (run : coreProgram.Rel rd (layerName first) args rets) : OutputWeights rd (args.getD 12 0) := by
  interval_cases first
  · exact fromBody (first := 0) (by decide)
      (coreProgram_find?_at (j := idx% «keccak_layer__L0») rfl (n := fn_idx% «keccak_layer__L0»))
      layer_body265 (fun _ => rfl) run
  · exact fromBody (first := 1) (by decide)
      (coreProgram_find?_at (j := idx% «keccak_layer__L1») rfl (n := fn_idx% «keccak_layer__L1»))
      layer_body264 (fun _ => rfl) run

end AnnexC.GuestPackingWeight
