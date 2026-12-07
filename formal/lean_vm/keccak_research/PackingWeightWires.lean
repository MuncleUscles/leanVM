import NativePackingWeight

/-! A raw inverse witness can replace division in Annex C's normalized χ and β
checks. All multiplications and additions below use the concrete signed
KoalaBear⁵ wire gates. Uniqueness and completeness apply at every challenge. -/
namespace AnnexC.PackingWeightWires
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open AnnexC.PackedEvaluation AnnexC.SignedArithmetic

noncomputable def wireWeight (s : E) := sum (instanceWeights (encode s))

theorem weight_eq (s : E) : wireWeight s = encode (sumE (keccakInstanceWeights s)) := by
  rw [wireWeight,instance_eq,sum_eq]

noncomputable def witness (s : E) (i : Wires) : Prop :=
  canonical i ∧ mulWords (wireWeight s) i = one

theorem witness_iff (s : E) (i : Wires) : witness s i ↔ i = encode (sumE (keccakInstanceWeights s))⁻¹ := by
  let k := sumE (keccakInstanceWeights s)
  have real : witness s (encode k⁻¹) := by
    refine ⟨SignedVerifier.encoding_ok _,?_⟩
    rw [weight_eq,mul_correct]
    change encode (k*k⁻¹) = encode 1
    rw [mul_inv_cancel₀ (NativePackingWeight.weight_sum_ne_zero s)]
  have unique : ∃! inv : Wires, witness s inv := by
    simpa only [witness,weight_eq,one] using NativePackingWeight.unique_signed_inverse s
  exact ⟨fun h => unique.unique h real, fun eq => eq ▸ real⟩

/-- The arithmetic part of the verifier with an inverse supplied as auxiliary
wire data. Both outputs are computed before their coordinatewise equality check. -/
noncomputable def chi (i w t0 t1 t2 : Wires) : Wires :=
  let u0 := mulWords t0 i
  let u1 := mulWords t1 i
  let u2 := mulWords t2 i
  mulWords w (addWords u0 (mulWords (addWords one u1) u2))

noncomputable def unscaleBatch (k i b t0 t1 t2 : Wires) : Wires :=
  mulWords k (addWords (mulWords t0 i)
    (mulWords b (addWords (mulWords t1 i) (mulWords b (mulWords t2 i)))))

/-- Eliminating the inverse witness gives exactly the pinned χ constraint and
batched scalar. Even a witness chosen after the transcript cannot change either.
The arbitrary incoming raw words are required to satisfy their signed Booleanity
constraints; the initial scalar values can be recovered uniquely. -/
theorem eliminate (s : E) (w t0 t1 t2 b v next : Wires)
    (cw : canonical w) (c0 : canonical t0) (c1 : canonical t1) (c2 : canonical t2)
    (cb : canonical b) (cv : canonical v) (cn : canonical next) :
    (∃ i : Wires, witness s i ∧ chi i w t0 t1 t2 = mulWords v (mulWords i i) ∧
      unscaleBatch (wireWeight s) i b t0 t1 t2 = next) ↔
    let k := sumE (keccakInstanceWeights s)
    decode w*(k*decode t0+(k+decode t1)*decode t2) = decode v ∧
    decode t0+decode b*(decode t1+decode b*decode t2) = decode next := by
  obtain ⟨w,rfl,_⟩ := (canonical_iff w).mp cw
  obtain ⟨t0,rfl,_⟩ := (canonical_iff t0).mp c0
  obtain ⟨t1,rfl,_⟩ := (canonical_iff t1).mp c1
  obtain ⟨t2,rfl,_⟩ := (canonical_iff t2).mp c2
  obtain ⟨b,rfl,_⟩ := (canonical_iff b).mp cb
  obtain ⟨v,rfl,_⟩ := (canonical_iff v).mp cv
  obtain ⟨next,rfl,_⟩ := (canonical_iff next).mp cn
  let k := sumE (keccakInstanceWeights s)
  have hk : k ≠ 0 := NativePackingWeight.weight_sum_ne_zero s
  have collapse (P : Wires → Prop) : (∃ i, witness s i ∧ P i) ↔ P (encode k⁻¹) := by
    constructor
    · rintro ⟨i,hi,hp⟩
      exact (witness_iff s i).mp hi ▸ hp
    · intro hp
      exact ⟨_,(witness_iff s _).mpr rfl,hp⟩
  rw [collapse]
  simp only [weight_eq,chi,unscaleBatch,one,mul_correct,add_correct,encode_injective.eq_iff,decode_encode]
  change (w*(t0*k⁻¹+(1+t1*k⁻¹)*(t2*k⁻¹)) = v*(k⁻¹*k⁻¹) ∧
    k*(t0*k⁻¹+b*(t1*k⁻¹+b*(t2*k⁻¹))) = next) ↔ _
  have check := (NativePackingWeight.verifier_chi_batch s w t0 t1 t2 b v).1
  change (w*(k*t0+(k+t1)*t2) = v ↔ w*(t0/k+(1+t1/k)*(t2/k)) = v/k^2) at check
  have batch : k*(t0*k⁻¹+b*(t1*k⁻¹+b*(t2*k⁻¹))) = t0+b*(t1+b*t2) := by field_simp [hk]
  rw [batch]
  apply and_congr_left'
  have pow : (k^2)⁻¹ = k⁻¹*k⁻¹ := by rw [← inv_pow,pow_two]
  simpa only [div_eq_mul_inv,pow] using check.symm

end AnnexC.PackingWeightWires
