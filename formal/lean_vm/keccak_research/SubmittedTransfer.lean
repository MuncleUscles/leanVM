import OpeningTables
import SubmittedOpening

namespace AnnexC.SubmittedTransfer

namespace Signed
export B_282cbefd0f7b3cb128c13454cc12523c75e3ab3a6cad4a7939fc68ab1899604d.AnnexC.OpeningTables (eqWeight fold rows folded cube target success opening_soundness)
export B_282cbefd0f7b3cb128c13454cc12523c75e3ab3a6cad4a7939fc68ab1899604d.AnnexC.OpeningSumcheck (packetEval average)
end Signed

open AnnexC.OpeningTables AnnexC.OpeningSumcheck
variable {F : Type} [Field F]

private theorem weight (p : List F) (i : Nat) : Signed.eqWeight p i = eqWeight p i := by
  induction p generalizing i with
  | nil => rfl
  | cons r rs ih => simp only [Signed.eqWeight,eqWeight,ih]

private theorem folding (f : Nat → F) (p : List F) : Signed.fold f p = fold f p := by
  simp only [Signed.fold,fold,weight]

private theorem rows_eq (L : Table F) (p : List F) : Signed.rows L p = rows L p := by
  simp only [Signed.rows,rows,folding]

private theorem folded_eq (L R : Table F) : Signed.folded L R = folded L R := by
  funext p
  simp only [Signed.folded,folded,folding]

private theorem cube_eq (f : List F → F) (n : Nat) (p : List F) :
    Signed.cube f n p = cube f n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Signed.cube,cube,ih]

private theorem honest_eq (L R : Table F) (p : List F) : Signed.target L R p = target L R p := by
  simp only [Signed.target,target,folded_eq,cube_eq]

variable [Fintype F] [DecidableEq F]

omit [Fintype F] in
private theorem terminal_eq (L R : Table F) (xs : List F → List F)
    (tape rest : List F → List (Option F)) : Signed.success L R xs tape rest = success L R xs tape rest := by
  funext p v
  simp only [Signed.success,success,rows_eq]
  rfl

omit [Fintype F] [DecidableEq F] in
private theorem update_eq (m : F × F) (v r : F) : Signed.packetEval m v r = packetEval m v r := rfl

omit [DecidableEq F] in
private theorem average_eq (M : List F → F → F × F) (pay : List F → F → ℚ)
    (n : Nat) (p : List F) (v : F) : Signed.average M pay n p v = average M pay n p v := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih => simp only [Signed.average,average,update_eq,ih]

/-- Import the literal signed bundle under its content-addressed namespace.
Transport the actual theorem across the companion's native module names. -/
theorem result [CharP F 2] (L R : Table F) (M : List F → F → F × F)
    (xs : List F → List F) (tape rest : List F → List (Option F)) (v : F) (wrong : v ≠ target L R []) :
    average M (success L R xs tape rest) 10 [] v ≤ 20/(Fintype.card F : ℚ) := by
  have bad : v ≠ Signed.target L R [] := by rwa [honest_eq]
  simpa only [terminal_eq,average_eq] using Signed.opening_soundness L R M xs tape rest v bad

end AnnexC.SubmittedTransfer
