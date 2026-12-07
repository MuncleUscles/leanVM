module

public import PackingMasks
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-! Interpret the pinned RMFE's literal bit operations in the target ring's Boolean wires. -/

@[expose] public section
namespace AnnexC.Rmfe

variable {F : Type} [CommRing F]

def bit (b : Bool) : F := if b then 1 else 0

/-- This polynomial encodes XOR on Boolean wires in any commutative ring. -/
def xorGate (a b : F) : F := a * (1 - b) + (1 - a) * b

private theorem xor_bits (a b : Bool) :
    xorGate (bit a : F) (bit b) = bit (a ^^ b) := by
  cases a <;> cases b <;> simp [bit, xorGate]

private theorem mul_bits (a b : Bool) :
    (bit a : F) * bit b = bit (a && b) := by
  cases a <;> cases b <;> simp [bit]

def parity (xs : List Bool) : Bool := xs.foldr Bool.xor false
def parityGate (xs : List F) : F := xs.foldr xorGate 0

private theorem parity_bits (xs : List Bool) :
    parityGate (xs.map (bit (F := F))) = bit (parity xs) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change xorGate (bit b) (parityGate (bs.map bit)) = bit (b ^^ parity bs)
    rw [ih, xor_bits]

/-- The rows of the binary embedding, grouped by the polynomial coefficient they feed. -/
def embedInputs (a : Fin 24) : List (Fin 16) :=
  (List.finRange 16).filter fun i => (embedMasks.getD i.val 0).testBit a.val

/-- Pairs of input degrees contributing to a carry-less product coefficient. -/
def productInputs (r : Fin 47) : List (Fin 24 × Fin 24) :=
  (List.finRange 24).flatMap fun a =>
    ((List.finRange 24).filter fun b => a.val + b.val == r.val).map fun b => (a, b)

/-- The product coefficients selected by an output bit's projection mask. -/
def projectionInputs (i : Fin 16) : List (Fin 47) :=
  (List.finRange 47).filter fun r => (projectMasks.getD i.val 0).testBit r.val

def embedded {α : Type} (addBits : List α → α) (u : Fin 16 → α) (a : Fin 24) : α :=
  addBits ((embedInputs a).map u)

def product {α : Type} (addBits : List α → α) (mul : α → α → α)
    (u v : Fin 16 → α) (r : Fin 47) : α :=
  addBits ((productInputs r).map fun p =>
    mul (embedded addBits u p.1) (embedded addBits v p.2))

def projected {α : Type} (addBits : List α → α) (p : Fin 47 → α) (i : Fin 16) : α :=
  addBits ((projectionInputs i).map p)

private theorem embedded_bits (u : Fin 16 → Bool) (a : Fin 24) :
    embedded parityGate (fun i => (bit (u i) : F)) a = bit (embedded parity u a) := by
  unfold embedded
  simpa only [List.map_map, Function.comp_def] using
    (parity_bits (F := F) ((embedInputs a).map u))

private theorem product_bits (u v : Fin 16 → Bool) (r : Fin 47) :
    product parityGate (· * ·) (fun i => (bit (u i) : F)) (fun i => bit (v i)) r =
      bit (product parity (· && ·) u v r) := by
  unfold product
  simp only [embedded_bits, mul_bits]
  simpa only [List.map_map, Function.comp_def] using
    (parity_bits (F := F) ((productInputs r).map fun p =>
      embedded parity u p.1 && embedded parity v p.2))

/-- For arbitrary input bits, all sixteen projection outputs of the odd-field gate
implementation equal the corresponding literal binary RMFE computation. -/
theorem packing_bits (u v : Fin 16 → Bool) (i : Fin 16) :
    projected parityGate
        (product parityGate (· * ·) (fun j => (bit (u j) : F)) (fun j => bit (v j))) i =
      bit (projected parity (product parity (· && ·) u v) i) := by
  unfold projected
  have h : product parityGate (· * ·) (fun j => (bit (u j) : F)) (fun j => bit (v j)) =
      fun r => bit (product parity (· && ·) u v r) := funext (product_bits u v)
  rw [h]
  simpa only [List.map_map, Function.comp_def] using
    (parity_bits (F := F) ((projectionInputs i).map (product parity (· && ·) u v)))

/-- The polynomial quotient used by the pnp KoalaBear quintic blueprint. -/
abbrev KoalaBear5 := AdjoinRoot
  ((Polynomial.X : Polynomial (ZMod 2130706433)) ^ 5 + Polynomial.X ^ 2 - 1)

/-- In the concrete quintic quotient, the RMFE's Boolean gates preserve the actual
binary coefficient and projection computations on every pair of 16-bit inputs. -/
theorem koalaBear_packing (u v : Fin 16 → Bool) (i : Fin 16) :
    projected parityGate
        (product parityGate (· * ·) (fun j => (bit (u j) : KoalaBear5)) (fun j => bit (v j))) i =
      bit (projected parity (product parity (· && ·) u v) i) :=
  packing_bits u v i

end AnnexC.Rmfe
