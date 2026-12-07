import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! At leanEthereum/leanVM@d3228718029c792de015f75f469624ba2ac8f080 the sixteen
embedding columns are in formal/Statement/Verifier/Keccak.lean:33–37. Lines 90–96
form their evaluations at the challenge. Lines 113–131 use their sum κ in the χ
check. The certificate below checks every column and does polynomial arithmetic
on binary coefficients, independently of any assumption that κ is nonzero. -/
namespace AnnexC.PackingWeight

variable {F : Type} [Field F]

def masks : List Nat :=
  [0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246,
   0x097cdc, 0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16]

def bits (m : Nat) : List Bool := (List.range 24).map m.testBit

def eval (s : F) : List Bool → F
  | [] => 0
  | b :: bs => (if b then 1 else 0) + s * eval s bs

def weights (s : F) := masks.map fun m => eval s (bits m)

/-- Literal transcriptions of Statement/Verifier/Multilinear.lean:37,42–46 and
Statement/Verifier/Keccak.lean:90–95, polymorphic in the challenge field. -/
def scalarSum (l : List F) := l.foldl (· + ·) 0

def powersFrom (a s : F) : Nat → List F
  | 0 => []
  | n+1 => a :: powersFrom (a*s) s n

def verifierWeights (s : F) :=
  let table := powersFrom 1 s 24
  masks.map fun m => scalarSum ((List.range 24).filterMap fun j =>
    if m.testBit j then some (table.getD j 0) else none)

theorem scalarSum_eq (l : List F) : scalarSum l = l.sum := by
  suffices h : ∀ a : F, l.foldl (· + ·) a = a+l.sum by simpa [scalarSum] using h 0
  induction l with
  | nil => simp
  | cons x l ih => intro a; rw [List.foldl_cons,ih,List.sum_cons,add_assoc]

private theorem powers_get (s : F) : ∀ n j a, j < n → (powersFrom a s n).getD j 0 = a*s^j
  | n+1, 0, a, _ => by simp [powersFrom]
  | n+1, j+1, a, h => by
    rw [powersFrom,List.getD_cons_succ,powers_get s n j _ (by omega),pow_succ]
    ring

private theorem eval_append (s : F) (a b : List Bool) :
    eval s (a++b) = eval s a + s^a.length * eval s b := by
  induction a with
  | nil => simp [eval]
  | cons x xs ih => simp only [List.cons_append,eval,ih,List.length_cons,pow_succ]; ring

theorem code_eq (s : F) : verifierWeights s = weights s := by
  have row (m : Nat) (n : Nat) (bound : n ≤ 24) :
      ((List.range n).filterMap (fun j => if m.testBit j then some ((powersFrom 1 s 24).getD j 0) else none)).sum =
        eval s ((List.range n).map m.testBit) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.filterMap_append,List.sum_append,ih (by omega),List.map_append,eval_append]
      have hn : n < 24 := by omega
      cases h : m.testBit n <;> simp [h,eval]
      simpa only [List.getD_eq_getElem?_getD,one_mul] using powers_get s 24 n 1 hn
  unfold verifierWeights weights bits
  apply List.map_congr_left
  intro m _
  rw [scalarSum_eq,row m 24 le_rfl]

private def plus : List Bool → List Bool → List Bool
  | [], b => b
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a ^^ b) :: plus as bs

private theorem eval_plus [CharP F 2] (s : F) : ∀ a b, eval s (plus a b) = eval s a + eval s b
  | [], b => by simp [plus,eval]
  | a :: as, [] => by simp [plus,eval]
  | a :: as, b :: bs => by
    simp only [plus,eval,eval_plus s as bs,mul_add]
    cases a <;> cases b <;> simp [← add_assoc,add_comm,CharTwo.add_self_eq_zero]

private def times (b : List Bool) : List Bool → List Bool
  | [] => []
  | a :: as => plus (if a then b else []) (false :: times b as)

private theorem eval_times [CharP F 2] (s : F) (b : List Bool) : ∀ a, eval s (times b a) = eval s a * eval s b
  | [] => by simp [times,eval]
  | a :: as => by cases a <;> simp [times,eval_plus,eval,eval_times s b as] <;> ring

private def square : List Bool → List Bool
  | [] => []
  | b :: bs => b :: false :: square bs

private theorem eval_square [CharP F 2] (s : F) : ∀ b, eval s (square b) = eval s b ^ 2
  | [] => by simp [square,eval]
  | a :: as => by
    have two : (2 : F) = 0 := by simpa only [one_add_one_eq_two] using CharTwo.add_self_eq_zero (1 : F)
    cases a <;> simp [square,eval,eval_square s as,add_sq,mul_pow,two] <;> ring

private def same : List Bool → List Bool → Bool
  | [], b => b.all (!·)
  | a :: as, [] => (!a) && as.all (!·)
  | a :: as, b :: bs => (a == b) && same as bs

private theorem zero_tail (s : F) : ∀ xs : List Bool, xs.all (!·) = true → eval s xs = 0
  | [], _ => rfl
  | b :: bs, h => by cases b <;> simp_all [eval,zero_tail s bs]

private theorem eval_same (s : F) : ∀ a b, same a b = true → eval s a = eval s b
  | [], b, h => (zero_tail s b h).symm
  | a :: as, [], h => zero_tail s (a :: as) h
  | a :: as, b :: bs, h => by
    obtain ⟨eq,tail⟩ := Bool.and_eq_true_iff.mp h
    have e : a = b := by simpa using eq
    rw [e,eval,eval,eval_same s as bs tail]

/-- Pairs (quotient, remainder) for the 23 successive squarings of X modulo
0xb1b9b1. Each identity is checked coefficient by coefficient. -/
private def steps : List (Nat × Nat) :=
  [(0,4),(0,16),(0,256),(0,65536),(0x2e3,0x242a33),(0xba360,0x622c65),
   (0x25b3a2,0x32ead3),(0x96519,0x5fab2c),(0x2c4910,0x2ae640),(0xb3e9b,0x224acb),
   (0xb86fd,0x36fd48),(0x94b2e,0x1c654e),(0x27592,0x4925a6),(0x2e8f47,0x5c1b43),
   (0x2c40cf,0x6e055a),(0x252549,0x7f5c3d),(0x27c4d1,0x2d9730),(0xb19e7,0x3082f7),
   (0x96eb1,0x7ed714),(0x27c68a,0x31017a),(0x96cea,0x22054e),(0xb86d3,0x7cd357),(0x27cd07,2)]

private def check (k : List Bool) (x : Nat) : List (Nat × Nat) → Bool
  | [] => x == 2
  | (q,r) :: rest => same (square (bits x)) (plus (times k (bits q)) (bits r)) && check k r rest

private def iter (s : F) : Nat → F
  | 0 => s
  | n+1 => iter s n ^ 2

private theorem iter_pow (s : F) (n : Nat) : iter s n = s ^ (2^n) := by
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [iter,ih,← pow_mul,pow_succ]

private theorem iter_add (s : F) (a b : Nat) : iter s (a+b) = iter (iter s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ,iter,ih,iter]

private theorem cycles (s : F) {k : Nat} (h : iter s k = s) (j : Nat) : iter s (k*j) = s := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,iter_add,ih,h]

private theorem checked [CharP F 2] (s : F) (k : List Bool) (root : eval s k = 0) :
    ∀ x steps, check k x steps = true → iter (eval s (bits x)) steps.length = eval s (bits 2)
  | x, [], h => by
    have hx : x = 2 := by simpa [check] using h
    subst x
    rfl
  | x, (q,r) :: rest, h => by
    obtain ⟨id,tail⟩ := Bool.and_eq_true_iff.mp h
    have he := eval_same s _ _ id
    rw [eval_square,eval_plus,eval_times,root,mul_zero,zero_add] at he
    rw [List.length_cons, Nat.add_comm, iter_add]
    change iter (eval s (bits x) ^ 2) rest.length = _
    rw [he]
    exact checked s k root r rest tail

private def combined (ms : List Nat) := ms.foldr (fun m bs => plus (bits m) bs) []

private theorem eval_combined [CharP F 2] (s : F) (ms : List Nat) :
    eval s (combined ms) = (ms.map fun m => eval s (bits m)).sum := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simpa [combined,eval_plus] using congrArg (eval s (bits m) + ·) ih

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem identities : same (combined masks) (bits 0xb1b9b1) = true ∧
    check (bits 0xb1b9b1) 2 steps = true := by decide +kernel

private theorem x_eval (s : F) : eval s (bits 2) = s := by
  change eval s [false,true,false,false,false,false,false,false,false,false,false,false,false,false,
    false,false,false,false,false,false,false,false,false,false] = s
  simp [eval]

private theorem at_zero : eval (0 : F) (bits 0xb1b9b1) = 1 := by
  change (1 : F) + 0 * _ = 1; simp

private theorem at_one [CharP F 2] : eval (1 : F) (bits 0xb1b9b1) = 1 := by
  change eval (1 : F) [true,false,false,false,true,true,false,true,true,false,false,true,true,true,
    false,true,true,false,false,false,true,true,false,true] = 1
  simp [eval,CharTwo.add_self_eq_zero]

/-- All sixteen native weights have nonzero sum for every native challenge, including
0 and 1. This gives χ normalization with no exceptional challenges. -/
theorem nonzero [CharP F 2] [Fintype F] (card : Fintype.card F = 2^128) (s : F) : (weights s).sum ≠ 0 := by
  intro zero
  have root : eval s (bits 0xb1b9b1) = 0 :=
    (eval_same s _ _ identities.1).symm.trans ((eval_combined s masks).trans zero)
  have h23 : iter s 23 = s := by
    have h := checked s _ root 2 steps identities.2
    rw [x_eval] at h; exact h
  have h128 : iter s 128 = s := by rw [iter_pow,← card,FiniteField.pow_card]
  have h897 := cycles s h23 39
  have h896 := cycles s h128 7
  rw [show 23*39 = 128*7+1 by decide,iter_add,h896] at h897
  have hh : s^2 = s := h897
  have alt : s * (s-1) = 0 := by linear_combination hh
  rcases mul_eq_zero.mp alt with h | h
  · subst s; exact one_ne_zero ((at_zero (F := F)).symm.trans root)
  · have one := sub_eq_zero.mp h
    subst s; exact one_ne_zero ((at_one (F := F)).symm.trans root)

/-- On every challenge, scaling the three scalar replies by the sum of the actual
packing weights is invertible. It preserves the verifier's weighted χ check and
its final quadratic batch, with the displayed output scalings. -/
theorem normalize [CharP F 2] [Fintype F] (card : Fintype.card F = 2^128)
    (s w t0 t1 t2 beta value : F) :
    let k := (weights s).sum
    k ≠ 0 ∧ (∃! a : F, k*a = 1) ∧
      ((weights s).map (· / k)).sum = 1 ∧
      (w*(k*t0+(k+t1)*t2) = value ↔
        w*(t0/k+(1+t1/k)*(t2/k)) = value/k^2) ∧
      (t0+beta*(t1+beta*t2))/k = t0/k+beta*(t1/k+beta*(t2/k)) := by
  let k := (weights s).sum
  have hk : k ≠ 0 := nonzero card s
  have scale (l : List F) : (l.map (· / k)).sum = l.sum / k := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih,add_div]
  refine ⟨hk, ⟨k⁻¹,mul_inv_cancel₀ hk,?_⟩, (scale _).trans (div_self hk), ?_, ?_⟩
  · intro y hy
    calc y = k⁻¹*(k*y) := by rw [← mul_assoc,inv_mul_cancel₀ hk,one_mul]
         _ = k⁻¹ := by rw [hy,mul_one]
  · change w*(k*t0+(k+t1)*t2) = value ↔ w*(t0/k+(1+t1/k)*(t2/k)) = value/k^2
    have he : w*(t0/k+(1+t1/k)*(t2/k))*k^2 = w*(k*t0+(k+t1)*t2) := by
      field_simp [hk]
    rw [eq_div_iff (pow_ne_zero 2 hk),he]
  · change (t0+beta*(t1+beta*t2))/k = t0/k+beta*(t1/k+beta*(t2/k))
    ring

/-- The selected statement uses the verifier's own power table, filtered masks,
left-to-right scalar sum, χ equation and next-claim batch. -/
theorem verifier_normalization [CharP F 2] [Fintype F] (card : Fintype.card F = 2^128)
    (s w t0 t1 t2 beta value : F) :
    let mu := verifierWeights s
    let k := scalarSum mu
    k ≠ 0 ∧ (∃! a : F, k*a = 1) ∧ scalarSum (mu.map (· / k)) = 1 ∧
      (w*(k*t0+(k+t1)*t2) = value ↔ w*(t0/k+(1+t1/k)*(t2/k)) = value/k^2) ∧
      (t0+beta*(t1+beta*t2))/k = t0/k+beta*(t1/k+beta*(t2/k)) := by
  simpa only [code_eq,scalarSum_eq] using normalize card s w t0 t1 t2 beta value

/-- The mask and equation certificate, parameterized only by the scalar field. -/
def Normalizes (F : Type) [Field F] : Prop := ∀ s w t0 t1 t2 beta value : F,
  let mu := verifierWeights s
  let k := scalarSum mu
  k ≠ 0 ∧ (∃! a : F, k*a = 1) ∧ scalarSum (mu.map (· / k)) = 1 ∧
    (w*(k*t0+(k+t1)*t2) = value ↔ w*(t0/k+(1+t1/k)*(t2/k)) = value/k^2) ∧
    (t0+beta*(t1+beta*t2))/k = t0/k+beta*(t1/k+beta*(t2/k))

/-- An unconditional instantiation in the mathematical field of order 2^128,
plus the representation-independent result used by leanVM's concrete two-limb field. -/
theorem deployed : Normalizes (GaloisField 2 128) ∧
    (∀ (K : Type) [Field K] [CharP K 2] [Fintype K], Fintype.card K = 2^128 → Normalizes K) := by
  have all (K : Type) [Field K] [CharP K 2] [Fintype K] (h : Fintype.card K = 2^128) :
      Normalizes K := verifier_normalization h
  refine ⟨?_, all⟩
  let _ : Fintype (GaloisField 2 128) := Fintype.ofFinite _
  apply all
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 128 (by decide)

end AnnexC.PackingWeight
