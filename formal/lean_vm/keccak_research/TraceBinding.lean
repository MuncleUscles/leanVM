module

public import Statement.Keccak
public import Mathlib.Data.Finset.Card

/-! Bind an ordered path through a batch of permutation rows to upstream's Keccak-256 sponge. -/

@[expose] public section
namespace AnnexC.Trace

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

abbrev Row := KeccakState × KeccakState

/-- Consume one row. The sponge itself supplies the expected 1600-bit input. -/
def readRow (input : KeccakState) : StateT (List Row) Option KeccakState := fun
  | (x, y) :: rest => if input = x then some (y, rest) else none
  | [] => none

/-- Run the upstream sponge against the indicated rows, consuming the complete path. -/
def replay (message : List UInt8) (path : List Row) : Option Digest256 := do
  let (digest, rest) ← (keccak256With readRow message).run path
  if rest.isEmpty then some digest else none

/-- The permutation supplies a row's output. Row validity is the obligation left to GKR. -/
def Valid (row : Row) : Prop := row.2 = keccakF1600 row.1

private def blockInput (s : KeccakState) (block : List UInt8) : KeccakState :=
  absorbBlockWith (m := Id) id s block

private theorem absorbBlock_eq {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (s : KeccakState) (block : List UInt8) :
    absorbBlockWith π s block = π (blockInput s block) := rfl

private theorem readRow_some {input output : KeccakState} {path rest : List Row}
    (h : (readRow input).run path = some (output, rest)) :
    path = (input, output) :: rest := by
  cases path with
  | nil => simp [readRow, StateT.run] at h
  | cons row tl =>
    rcases row with ⟨x, y⟩
    simp only [readRow, StateT.run] at h
    split at h
    · rename_i hx
      cases hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rfl
    · cases h

private theorem absorb_sound (π : KeccakState → KeccakState) (n : Nat) (s : KeccakState) (data : List UInt8)
    (path rest : List Row) (out : KeccakState)
    (h : (absorbWith readRow n s data).run path = some (out, rest)) :
    path.length = rest.length + (n + 1) ∧
      ((∀ row ∈ path, row.2 = π row.1) →
        out = absorbWith (m := Id) π n s data) := by
  induction n generalizing s data path with
  | zero =>
    rw [absorbWith, absorbBlock_eq] at h
    have hpath := readRow_some h
    rw [hpath]
    refine ⟨by simp, fun hv => ?_⟩
    rw [absorbWith, absorbBlock_eq]
    exact hv _ (.head _)
  | succ n ih =>
    rw [absorbWith, absorbBlock_eq] at h
    generalize hinput : blockInput s (data.take rate) = input at h
    change ((readRow input path).bind
      (fun z => absorbWith readRow n z.1 (data.drop rate) z.2)) = some (out, rest) at h
    cases hr : readRow input path with
    | none => simp [hr] at h
    | some result =>
      rcases result with ⟨next, tail⟩
      rw [hr] at h
      have hi := ih next (data.drop rate) tail h
      have hpath := readRow_some hr
      rw [hpath]
      refine ⟨by simp [hi.1, Nat.add_assoc], fun hv => ?_⟩
      have hy : next = π input := hv _ (.head _)
      rw [absorbWith, absorbBlock_eq, hinput]
      change out = absorbWith (m := Id) π n (π input) (data.drop rate)
      rw [← hy]
      exact hi.2 (fun r hr' => hv r (List.mem_cons_of_mem _ hr'))

/-- Replay of the upstream byte sponge can discharge its permutation calls against
any deterministic permutation implementation that agrees on the rows it consumed. -/
theorem replay_sound_with (π : KeccakState → KeccakState)
    {message : List UInt8} {path : List Row} {digest : Digest256}
    (accepted : replay message path = some digest) :
    path.length = message.length / rate + 1 ∧
      ((∀ row ∈ path, row.2 = π row.1) → digest = keccak256With (m := Id) π message) := by
  simp only [replay, keccak256With, StateT.run, bind, StateT.bind, pure, StateT.pure] at accepted
  cases he : (absorbWith readRow (message.length / rate) (Vector.replicate 25 0) message) path with
  | none => simp [he] at accepted
  | some result =>
    rcases result with ⟨s, rest⟩
    cases rest with
    | cons r rs => simp [he] at accepted
    | nil =>
      simp [he] at accepted
      have ha := absorb_sound π _ _ _ _ _ _ he
      refine ⟨by simpa using ha.1, fun hv => ?_⟩
      apply Vector.toArray_inj.mp
      rw [← accepted, ha.2 hv]
      rfl

/-- For every byte string, replay consumes one call per full rate block and one padded
call. If every consumed row is a true permutation pair, the digest is upstream's hash. -/
theorem replay_sound {message : List UInt8} {path : List Row} {digest : Digest256}
    (accepted : replay message path = some digest) :
    path.length = message.length / rate + 1 ∧
      ((∀ row ∈ path, Valid row) → digest = keccak256 message) :=
  replay_sound_with keccakF1600 accepted

/-- Paths may repeat or share row indices. A wrong accepted digest implies that a row
on this message's path has an incorrect permutation output. -/
theorem wrong_digest_has_bad_row {ι : Type} (rows : ι → Row) (indices : List ι)
    {message : List UInt8} {digest : Digest256}
    (accepted : replay message (indices.map rows) = some digest)
    (wrong : digest ≠ keccak256 message) :
    ∃ i ∈ indices, ¬ Valid (rows i) := by
  classical
  apply Classical.byContradiction
  intro h
  apply wrong
  apply (replay_sound accepted).2
  intro row hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact Classical.byContradiction fun hbad => h ⟨i, hi, hbad⟩

private theorem readRow_self (input output : KeccakState) (rest : List Row) :
    readRow input ((input, output) :: rest) = some (output, rest) := by
  simp [readRow]

private theorem prepend_row {α : Type} (next : KeccakState → StateT (List Row) Option α)
    (input output : KeccakState) (tail : List Row) :
    ((readRow input >>= next).run ((input, output) :: tail)) = (next output).run tail := by
  change ((readRow input _).bind (fun z => next z.1 z.2)) = _
  rw [readRow_self]
  rfl

private theorem absorb_complete (n : Nat) (s : KeccakState) (data : List UInt8) :
    ∃ path : List Row, (∀ row ∈ path, Valid row) ∧
      (absorbWith readRow n s data).run path =
        some (absorbWith (m := Id) keccakF1600 n s data, []) := by
  induction n generalizing s data with
  | zero =>
    let input := blockInput s (padBlock data)
    refine ⟨[(input, keccakF1600 input)], ?_, ?_⟩
    · simpa only [List.mem_singleton, forall_eq] using (show Valid (input, keccakF1600 input) from rfl)
    · simp only [absorbWith, absorbBlock_eq, StateT.run]
      exact readRow_self _ _ []
  | succ n ih =>
    let input := blockInput s (data.take rate)
    obtain ⟨tail, hv, ht⟩ := ih (keccakF1600 input) (data.drop rate)
    refine ⟨(input, keccakF1600 input) :: tail, ?_, ?_⟩
    · intro row hr
      rcases List.mem_cons.mp hr with rfl | hr
      · rfl
      · exact hv _ hr
    · rw [absorbWith, absorbBlock_eq, absorbWith, absorbBlock_eq]
      exact (prepend_row (fun st => absorbWith readRow n st (data.drop rate))
        input (keccakF1600 input) tail).trans ht

/-- Every message has an honest path through a batch of permutation rows. -/
theorem replay_complete (message : List UInt8) :
    ∃ path : List Row, (∀ row ∈ path, Valid row) ∧
      replay message path = some (keccak256 message) := by
  obtain ⟨path, hv, ht⟩ := absorb_complete (message.length / rate) (Vector.replicate 25 0) message
  refine ⟨path, hv, ?_⟩
  simp only [replay, keccak256With, StateT.run, bind, StateT.bind, pure, StateT.pure] at *
  rw [ht]
  rfl

/-- Split the actual permutation around a supplied middle state. At the pinned verifier's
depth of 12 these are the two consecutive halves of the same 24-round constant table. -/
def SegmentChecks (cut : Nat) (row : Row) (middle : KeccakState) : Prop :=
  middle = (keccakRC.take cut).foldl Keccak.round row.1 ∧
    row.2 = (keccakRC.drop cut).foldl Keccak.round middle

private theorem valid_of_segments {cut : Nat} {row : Row} {middle : KeccakState}
    (h : SegmentChecks cut row middle) : Valid row := by
  obtain ⟨rfl, ho⟩ := h
  unfold Valid keccakF1600
  simpa only [← List.foldl_append, List.take_append_drop] using ho

/-- If a replayed digest is wrong, some row it used fails the first or the second
12-round relation for its supplied middle state. The same row may occur repeatedly. -/
theorem wrong_digest_has_bad_segment {ι : Type} (rows : ι → Row) (middle : ι → KeccakState)
    (indices : List ι) {message : List UInt8} {digest : Digest256}
    (accepted : replay message (indices.map rows) = some digest)
    (wrong : digest ≠ keccak256 message) :
    ∃ i ∈ indices, ¬ SegmentChecks 12 (rows i) (middle i) := by
  obtain ⟨i, hi, hbad⟩ := wrong_digest_has_bad_row rows indices accepted wrong
  exact ⟨i, hi, fun h => hbad (valid_of_segments h)⟩

/-- On a finite tape space the same batch error budget covers all replayed messages.
Rows, middle states and the verifier's acceptance can depend on the entire tape. -/
theorem batch_error_count {Ω ι : Type} (tapes : Finset Ω) (accepts : Ω → Prop)
    (rows : Ω → ι → Row) (middle : Ω → ι → KeccakState) :
    let badDigest := fun t => ∃ (msg : List UInt8) (path : List ι) (digest : Digest256),
      replay msg (path.map (rows t)) = some digest ∧ digest ≠ keccak256 msg
    let badSegment := fun t => ∃ i, ¬ SegmentChecks 12 (rows t i) (middle t i)
    open Classical in
    (tapes.filter fun t => accepts t ∧ badDigest t).card ≤
      (tapes.filter fun t => accepts t ∧ badSegment t).card := by
  classical
  dsimp only
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht, ha, msg, path, digest, hr, hw⟩ := Finset.mem_filter.mp ht
  obtain ⟨i, _, hi⟩ := wrong_digest_has_bad_segment (rows t) (middle t) path hr hw
  exact Finset.mem_filter.mpr ⟨ht, ha, i, hi⟩

end AnnexC.Trace
