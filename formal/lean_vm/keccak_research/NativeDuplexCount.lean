import DuplexRuns

/-! Exact metering of native scalar transcript operations at leanVM@d3228718.
Prior work: Keccak research PR #144 gives the successful-call formulas from
the Rust source and a Python trace. The definitions and proof below bind the
meter to the native Keccak program's returned histories, and separately to
the actual sponge's read, sample and nonce instructions. -/
namespace AnnexC.NativeDuplexCount
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash

def calls (height : Nat) := 12 * (24 + (height - 4 + 1)) + 38
def words (height : Nat) := 12 * (84 + 2 * (height - 4 + 1)) + 98

private def emptyAt (c w : Nat) : Meter := ⟨0,false,c,w⟩

private theorem eqRounds (n c w : Nat) :
    (skSum 3 (List.replicate n true)).foldlM step (emptyAt c w) =
      some (emptyAt (c+n) (w+2*n)) := by
  induction n generalizing c w with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [skSum, List.flatMap_cons, List.foldlM_append]
    change (skSum 3 (List.replicate n true)).foldlM step (emptyAt (c+1) (w+2)) = _
    rw [ih]
    congr 2 <;> omega

private def layerStart : List Op :=
  List.replicate productBits .read ++ skGrind (grindingBits (productBits - 1)) ++ [.sample]

private def layerEnd : List Op :=
  skSum 4 (List.replicate keccakLocalBits false) ++
    List.replicate 3 .read ++ skGrind (grindingBits 2) ++ [.sample]

private def offset (c w : Nat) (m : Meter) : Meter :=
  {m with calls := c+m.calls, words := w+m.words}

private theorem step_offset (c w : Nat) (m : Meter) (op : Op) :
    step (offset c w m) op = (step m op).map (offset c w) := by
  cases m with
  | mk r saved nc nw =>
    cases op <;> cases saved <;> by_cases full : r = rateScalars <;>
      simp [step,offset,observe,sample,nonce,full,Nat.add_assoc]

private theorem fold_offset (ops : List Op) (m : Meter) (c w : Nat) :
    ops.foldlM step (offset c w m) = (ops.foldlM step m).map (offset c w) := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.foldlM_cons,step_offset]
    cases h : step m op with
    | none => rfl
    | some m' => exact ih m'

private theorem start_count (r c w : Nat) (hr : r = 0 ∨ r = 1) :
    layerStart.foldlM step (⟨r,false,c,w⟩ : Meter) =
      some (emptyAt (c+12+r) (w+48)) := by
  have zero : layerStart.foldlM step (⟨r,false,0,0⟩ : Meter) =
      some (emptyAt (12+r) 48) := by
    rcases hr with rfl | rfl <;> decide +kernel
  have result := fold_offset layerStart (⟨r,false,0,0⟩ : Meter) c w
  rw [zero] at result
  simpa [offset,emptyAt,Nat.add_assoc] using result

private theorem end_count (c w : Nat) :
    layerEnd.foldlM step (emptyAt c w) = some (emptyAt (c+12) (w+36)) := by
  have zero : layerEnd.foldlM step (emptyAt 0 0) = some (emptyAt 12 36) := by decide +kernel
  have result := fold_offset layerEnd (emptyAt 0 0) c w
  rw [zero] at result
  simpa [offset,emptyAt] using result

private theorem then_count {xs ys : List Op} {a b d : Meter}
    (first : xs.foldlM step a = some b) (second : ys.foldlM step b = some d) :
    (xs ++ ys).foldlM step a = some d := by
  rw [List.foldlM_append,first]
  exact second

private theorem layer_count (r P c w : Nat) (hr : r = 0 ∨ r = 1) :
    (skLayer P).foldlM step (⟨r,false,c,w⟩ : Meter) =
      some (emptyAt (c + (24+P) + r) (w + (84+2*P))) := by
  have shape : skLayer P = layerStart ++ (skSum 3 (List.replicate P true) ++ layerEnd) := by
    simp [skLayer,layerStart,layerEnd,List.append_assoc]
  rw [shape]
  have count := then_count (start_count r c w hr)
    (then_count (eqRounds P (c+12+r) (w+48)) (end_count _ _))
  convert count using 3 <;> omega

private theorem layers_count (n P c w : Nat) :
    (List.replicate n (skLayer P)).flatten.foldlM step (emptyAt c w) =
      some (emptyAt (c+n*(24+P)) (w+n*(84+2*P))) := by
  induction n generalizing c w with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons]
    have count := then_count (layer_count 0 P c w (Or.inl rfl))
      (ih (c+(24+P)) (w+(84+2*P)))
    simpa only [emptyAt,Nat.succ_mul,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using count

private def beforeLayers : List Op :=
  skGrind (grindingBits (keccakSegmentBits + keccakLaneBits)) ++
    List.replicate keccakSegmentBits .sample ++ List.replicate keccakLaneBits .sample ++ [.read]

private def afterLayers : List Op :=
  skOpen ++ [.read] ++ skSum 3 (List.replicate 4 false) ++ skOpen ++ List.replicate kBits .read

private theorem before_count (r : Nat) :
    beforeLayers.foldlM step (⟨r,false,0,0⟩ : Meter) = some ⟨1,false,6,1⟩ := rfl

private theorem after_count (c w : Nat) :
    afterLayers.foldlM step (emptyAt c w) = some ⟨4,false,c+31,w+97⟩ := by
  have zero : afterLayers.foldlM step (emptyAt 0 0) = some ⟨4,false,31,97⟩ := by decide +kernel
  have result := fold_offset afterLayers (emptyAt 0 0) c w
  rw [zero] at result
  simpa [offset,emptyAt] using result

/-- All point heights and fresh entry occupancies follow the same closed form. -/
theorem skeleton_count (L r : Nat) :
    (skKeccak L).foldlM step (⟨r,false,0,0⟩ : Meter) =
      some ⟨4,false,calls L,words L⟩ := by
  let P := L - 4 + 1
  have shape : skKeccak L = beforeLayers ++
      (skLayer P ++ ((List.replicate 11 (skLayer P)).flatten ++ afterLayers)) := by
    have mid : (List.range keccakDepth).flatMap (fun _ ↦ skLayer (L - 4 + keccakSegmentBits)) =
        skLayer P ++ (List.replicate 11 (skLayer P)).flatten := rfl
    unfold skKeccak beforeLayers afterLayers
    rw [mid]
    simp only [List.append_assoc]
  rw [shape]
  have count := then_count (before_count r) (then_count (layer_count 1 P 6 1 (Or.inr rfl))
    (then_count (layers_count 11 P _ _) (after_count _ _)))
  convert count using 3 <;> simp only [calls,words,P] <;> omega

/-- Applies to every actual successful return history, including arbitrary
scalar replies. The measured result is independent of the entry occupancy. -/
theorem returned_count (logSteps : Nat) (inst out : List E) (h : List Ev) (v : _)
    (ret : (verifyKeccak logSteps inst out).after h = some (.ret v))
    (r : Nat) :
    (h.map Ev.op).foldlM step (⟨r,false,0,0⟩ : Meter) =
      some ⟨4,false,calls inst.length,words inst.length⟩ := by
  rw [(skel_verifyKeccak _ _ _).1 h v ret]
  exact skeleton_count _ _

/-- Actual permutation calls, consumed stream words and final sponge occupancy
for every successful native Keccak reduction and every pure permutation. -/
theorem successful (perm : KeccakState → KeccakState) (logSteps : Nat) (inst out : List E)
    (s t : VerifierProgramState) (v : _) (total : Nat) (fresh : s.sponge.ground = none)
    (ret : (Compile.run (counted perm) (verifyKeccak logSteps inst out) s).run 0 = (some (v,t),total)) :
    total = calls inst.length ∧ words inst.length + t.stream.length = s.stream.length ∧
      t.sponge.pending.length = 4 ∧ t.sponge.ground = none := by
  obtain ⟨h,hh,hm⟩ := counted_history perm _ s 0 0 ret
  have hf := returned_count logSteps inst out h v hh s.sponge.pending.length
  have initial : mark s.sponge 0 0 = ⟨s.sponge.pending.length,false,0,0⟩ := by simp [mark,fresh]
  rw [initial] at hm
  obtain ⟨pending,ground,actual,used⟩ := hm _ hf
  refine ⟨actual.symm,by simpa only [Nat.zero_add] using used,pending.symm,?_⟩
  cases hg : t.sponge.ground with
  | none => rfl
  | some x => simp [hg] at ground

theorem height_sixteen : calls 16 = 482 ∧ words 16 = 1418 := by decide

end AnnexC.NativeDuplexCount
