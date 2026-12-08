import NativeIvRepeatLaw
namespace AnnexC.IvDistribution
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front
open AnnexC.BusWalk AnnexC.OodEntry AnnexC.FreshOod AnnexC.IvHash AnnexC.HeaderRisk
open OracleComp OracleSpec MeasureTheory Finset
open scoped ENNReal
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
local notation "R" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.firstRepeat
local notation "V" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.available
local notation "Skey" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.seed
local notation "Akey" => B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.absorbInput
theorem versionTag_eq : versionTag = [108, 101, 97, 110, 118, 109, 45, 118, 49] := by
  unfold versionTag
  rw [String.toUTF8_eq_toByteArray, ← String.utf8Encode_toList]
  have hc : "leanvm-v1".toList = [Char.ofNat 108, Char.ofNat 101, Char.ofNat 97, Char.ofNat 110,
      Char.ofNat 118, Char.ofNat 109, Char.ofNat 45, Char.ofNat 118, Char.ofNat 49] := by
    simp
  rw [hc]
  simp [List.utf8Encode, String.utf8EncodeChar]
  have hb : ([108, 101, 97, 110, 118, 109, 45, 118, 49] : List UInt8).toByteArray =
      ⟨#[108, 101, 97, 110, 118, 109, 45, 118, 49]⟩ := by
    cases h : ([108, 101, 97, 110, 118, 109, 45, 118, 49] : List UInt8).toByteArray with
    | mk d => rw [← List.data_toByteArray, h]
  rw [hb]
  decide +kernel

theorem same_bytes (code : List K) : B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.ivBytes (code.map K.lane) = ivData code := by
  unfold B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.ivBytes ivData
  rw [versionTag_eq,List.flatMap_map]
  rfl

theorem same_head (n : Nat) (data : List UInt8) : B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.headBlock n data = firstBlock n data := by
  cases n <;> rfl

theorem same_walk (n : Nat) (data : List UInt8) :
    (B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.laterBlocks n data).map absorbInput = subsequent n data := by
  induction n generalizing data with
  | zero => rfl
  | succ n ih => simp only [B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.laterBlocks,List.map_cons,same_head,subsequent,ih]; rfl

/-- The selected portable bound applied directly to leanVM's own padded bytecode hash,
live random-permutation log and transcript seed. -/
theorem native_seed225 (prog : LeanIsaProgram) (d : Digest256) :
    mean ((fiatShamirIvWith perm (bytecodeWords prog)).run []) (fun p =>
      Rom.ind (Common.forwardLookup p.2 (seedInput p.1 d) ≠ none)) ≤ (2:ℝ≥0∞)⁻¹ ^ 225 := by
  let code := bytecodeWords prog
  let data := ivData code
  let n := data.length / KeccakHash.rate
  let bs := B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.laterBlocks n data
  let x := initialIvQuery code
  have cap : (code.map K.lane).length ≤ 2^34 := by
    rw [List.length_map]
    dsimp [code]
    rw [length_bytecodeWords]
    have h : prog.logSize ≤ 30 := prog.logSize_le
    exact Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) (show prog.logSize+4 ≤ 34 by omega)
  have short : ([] : Edges).length+bs.length < 2^1600 := by
    simp only [List.length_nil,Nat.zero_add,bs,B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.later_length]
    have := whole_blocks prog
    change (ivData (bytecodeWords prog)).length / KeccakHash.rate < 2^1600
    omega
  have transfer := walk_transfer d bs x [] rfl short
  rw [iv_exact,StateT.run_map,mean_map']
  change mean ((walk (subsequent n data) x).run []) (fun p =>
    Rom.ind (Common.forwardLookup p.2 (seedInput (digestOf p.1) d) ≠ none)) ≤ _
  rw [←same_walk]
  apply transfer.trans
  have event_eq : R d bs x (inputs []) (outputs []) = B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.bytecodeSeedRisk (code.map K.lane) d := by
    unfold B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.bytecodeSeedRisk
    rw [same_bytes]
    change R d bs x (inputs []) (outputs []) = R d bs (Akey (B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.headBlock n data) (Vector.replicate 25 0)) ∅ ∅
    rw [same_head]
    rfl
  rw [event_eq]
  have result := B_7c81706737eb72e5d51e5505ad3fc803f1675def8425cfcae157e219dce4b56f.AnnexC.IvCollision.bytecode_seed_bound (code.map K.lane) d cap
  have numeric : liftQ ((2:ℚ)⁻¹ ^ 225) = (2:ℝ≥0∞)⁻¹ ^ 225 := by
    unfold liftQ
    push_cast
    rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [←numeric]
  apply ENNReal.ofReal_le_ofReal
  exact_mod_cast result
end AnnexC.IvDistribution
