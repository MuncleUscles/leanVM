import NativeMiddle
import TraceBinding
import LeanVM.Protocol.KeccakHash
import LeanVM.Protocol.KeccakAbsorb

namespace AnnexC.NativeBytes
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open B_40a6882ca36d74527677f309b2d217b48d658d50bcc7a0076bcfb2e21ff53290.Keccak256Pad
namespace H
export LeanVM.Protocol.KeccakHash (rate littleEndianLane digestBytes keccak256)
end H

private def packed (bytes : List UInt8) : UInt64 :=
  (List.range 8).foldl (fun acc k => acc ||| ((bytes.getD k 0).toUInt64 <<< (8*k).toUInt64)) 0

private def packByte (byte acc : BitVec 64) : BitVec 64 := (acc <<< (8 : Nat)) ||| byte

private theorem place_byte (byte acc : BitVec 64) (n : Nat) :
    packByte byte acc <<< n = (byte <<< n) ||| (acc <<< (8+n)) := by
  rw [packByte, BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, BitVec.or_comm]

private theorem pack_words (a b c d e f g h : BitVec 64) :
    [a,b,c,d,e,f,g,h].foldr packByte 0#64 =
      0#64 ||| (a <<< (0 : Nat)) ||| (b <<< (8 : Nat)) ||| (c <<< (16 : Nat)) ||| (d <<< (24 : Nat)) |||
        (e <<< (32 : Nat)) ||| (f <<< (40 : Nat)) ||| (g <<< (48 : Nat)) ||| (h <<< (56 : Nat)) := by
  simp only [List.foldr_cons, List.foldr_nil]
  rw [← BitVec.shiftLeft_zero (packByte a _)]
  rw [place_byte a _ 0, place_byte b _ 8, place_byte c _ 16, place_byte d _ 24,
    place_byte e _ 32, place_byte f _ 40, place_byte g _ 48, place_byte h _ 56]
  simp only [BitVec.zero_shiftLeft, BitVec.or_zero, BitVec.zero_or, BitVec.shiftLeft_zero, BitVec.or_assoc]

private theorem packed_eq (xs : List UInt8) (len : 8 ≤ xs.length) :
    le64 (xs.take 8) = packed xs := by
  match xs,len with
  | a::b::c::d::e::f::g::h::rest,_ =>
    simp only [le64,packed,List.range_succ,List.range_zero,List.nil_append,List.cons_append,
      List.take_succ_cons,List.take_zero,List.foldr_cons,List.foldr_nil,List.foldl_cons,
      List.foldl_nil,List.getD_cons_zero,List.getD_cons_succ]
    apply UInt64.toBitVec_inj.mp
    exact pack_words a.toUInt64.toBitVec b.toUInt64.toBitVec c.toUInt64.toBitVec
      d.toUInt64.toBitVec e.toUInt64.toBitVec f.toUInt64.toBitVec g.toUInt64.toBitVec h.toUInt64.toBitVec

private theorem dropped {α : Type} (xs : List α) (n i : Nat) (d : α) :
    (xs.drop n).getD i d = xs.getD (n+i) d := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem lane_load (b : List UInt8) (i : Nat) (h : 8*i+8 ≤ b.length) :
    le64 ((b.drop (8*i)).take 8) = H.littleEndianLane b i := by
  rw [packed_eq _ (by simp [List.length_drop]; omega)]
  simp only [packed,H.littleEndianLane,dropped]

theorem padding (xs : List UInt8) : padBlock xs 1 = KeccakHash.padBlock xs := by
  have eq (b : List UInt8) (j : Nat) (v : UInt8) :
      xorAt b j v = b.modify j (· ^^^ v) := by
    induction b generalizing j with
    | nil => cases j <;> rfl
    | cons a t ih => cases j with
      | zero => rfl
      | succ j =>
        change a :: xorAt t j v = a :: t.modify j (· ^^^ v)
        rw [ih]
  simp only [padBlock,KeccakHash.padBlock,eq]
  rfl

private def before (s : KeccakState) (b : List UInt8) : KeccakState :=
  Vector.ofFn fun i => if i.val < 17 then Keccak.lane s i ^^^ H.littleEndianLane b i else Keccak.lane s i

private theorem read (s : KeccakState) (i : Nat) : lane s.toList i = Keccak.lane s i := by
  simp only [lane,Keccak.lane,List.getD_eq_getElem?_getD,Array.getD_eq_getD_getElem?]
  change s.toArray.toList[i]?.getD 0 = s.toArray[i]?.getD 0
  rw [Array.getElem?_toList]

theorem xor_eq (s : KeccakState) (b : List UInt8) (hb : b.length = 136) :
    xorBlock s.toList b = (before s b).toList := by
  unfold xorBlock before
  rw [Vector.toList_ofFn]
  apply List.ext_getElem (by simp)
  intro j hp hq
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn,read]
  by_cases rate : j<17
  · simp only [rate,ite_true,lane_load b j (by omega)]
  · simp only [rate,ite_false]

theorem absorb_block (s : KeccakState) (b : List UInt8) (hb : b.length = 136) :
    absorb keccakF s.toList b = (KeccakHash.absorbBlock s b).toList := by
  unfold absorb
  rw [xor_eq s b hb,DerivedRoundCompat.permutation]
  rfl

private theorem padded_length (t : List UInt8) (ht : t.length < 136) : (padBlock t 1).length = 136 := by
  simp [padBlock,xorAt]
  omega

private theorem absorb_all (bs : List (List UInt8)) (t : List UInt8) (s : KeccakState)
    (ht : t.length < 136) (hb : ∀ b ∈ bs, b.length = 136) :
    absorb keccakF (bs.foldl (absorb keccakF) s.toList) (padBlock t 1) =
      (KeccakHash.absorb bs.length s (bs.flatten ++ t)).toList := by
  induction bs generalizing s with
  | nil =>
    simp only [List.foldl_nil,List.length_nil,List.flatten_nil,List.nil_append,KeccakHash.absorb]
    rw [absorb_block s _ (padded_length t ht), padding]
  | cons b bs ih =>
    have len : b.length = 136 := hb _ (List.mem_cons_self ..)
    have take : (b ++ (bs.flatten ++ t)).take KeccakHash.rate = b := by
      change (b ++ _).take 136 = b
      rw [← len, List.take_left]
    have drop : (b ++ (bs.flatten ++ t)).drop KeccakHash.rate = bs.flatten ++ t := by
      change (b ++ _).drop 136 = _
      rw [← len, List.drop_left]
    simp only [List.foldl_cons, List.length_cons,List.flatten_cons,List.append_assoc,KeccakHash.absorb]
    rw [take,drop,absorb_block s b len]
    exact ih _ (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))

theorem squeeze_state (s : KeccakState) : squeeze s.toList =
    H.digestBytes #v[Keccak.lane s 0,Keccak.lane s 1,Keccak.lane s 2,Keccak.lane s 3] := by
  simp only [squeeze,H.digestBytes,List.range_succ,List.range_zero,List.cons_append,List.nil_append,
    List.flatMap_cons,List.flatMap_nil,read]
  rfl

section
open LeanVM.Protocol.KeccakHash

/-- The pinned decoder is injective on each eight-byte word. Fixed word width
allows cancellation one word at a time for lists of equal length. -/
private theorem words_injective (xs ys : List UInt64) (size : xs.length = ys.length)
    (encoded : xs.flatMap wordBytes = ys.flatMap wordBytes) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      have len : (wordBytes x).length = (wordBytes y).length := by simp [wordBytes]
      simp only [List.flatMap_cons] at encoded
      obtain ⟨eq, rest⟩ := List.append_inj encoded len
      exact congrArg₂ List.cons (wordBytes_injective eq) (ih ys (Nat.succ.inj size) rest)

theorem digest_injective : Function.Injective digestBytes := by
  intro a b eq
  apply Vector.toArray_inj.mp
  apply Array.toList_inj.mp
  exact words_injective a.toList b.toList (by simp) eq
end

/-- All byte strings, including the 135-byte suffix and exact multiples of the rate. -/
theorem digest_bytes (m : List UInt8) : specHash keccakF 1 m = H.digestBytes (H.keccak256 m) := by
  rw [←sponge_eq,vmHash,KeccakHash.keccak256_eq_absorb]
  have e := absorb_all (blocks m) (tail m) (Vector.replicate 25 0)
    (by rw [tail_length]; omega) (blocks_len m)
  rw [blocks_length,split] at e
  simp only [Vector.toList_replicate] at e
  rw [e,squeeze_state]
  rfl

end AnnexC.NativeBytes
