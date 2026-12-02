import Proofs.CoinvariantModel
import Proofs.CyclicCommutantSpanning
import Proofs.SeminormalTableauProjector
import Mathlib.Tactic.NoncommRing

namespace SeminormalCertificate

open scoped BigOperators

private abbrev Column := CoinvariantModel.Column
private abbrev Columns := CoinvariantModel.ColumnMatrix
private abbrev Mat := Matrix (Fin 24) (Fin 24) ℤ
private abbrev mat : Columns → Mat := CoinvariantModel.matrix

private def cadd (A B : Columns) : Columns := fun j => A j ++ B j
private def scale (c : ℤ) (xs : Column) : Column := xs.map fun (k, d) => (k, c * d)
private def cscale (c : ℤ) (A : Columns) : Columns := fun j => scale c (A j)
private def cmul (A B : Columns) : Columns := fun j =>
  (B j).flatMap fun (k, c) => scale c (A k)
private def cone : Columns := fun j => [(j, 1)]
private def cpow (A : Columns) : Nat → Columns
  | 0 => cone
  | n + 1 => cmul (cpow A n) A

private def applyColumn (v : Fin 24 → ℤ) : Column → ℤ
  | [] => 0
  | (i, c) :: xs => c * v i + applyColumn v xs

private theorem apply_append (v : Fin 24 → ℤ) (xs ys : Column) :
    applyColumn v (xs ++ ys) = applyColumn v xs + applyColumn v ys := by
  induction xs with
  | nil => simp [applyColumn]
  | cons p xs ih => obtain ⟨j, c⟩ := p; simp [applyColumn, ih, add_assoc]

private theorem apply_scale (v : Fin 24 → ℤ) (c : ℤ) (xs : Column) :
    applyColumn v (scale c xs) = c * applyColumn v xs := by
  induction xs with
  | nil => simp [scale, applyColumn]
  | cons p xs ih => obtain ⟨j, d⟩ := p; simp [scale, applyColumn, ← ih, mul_add, mul_assoc]

private theorem apply_flatMap (v : Fin 24 → ℤ) (A : Columns) (xs : Column) :
    applyColumn v (xs.flatMap fun (k,c) => scale c (A k)) =
      applyColumn (fun k => applyColumn v (A k)) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j, c⟩ := p
    simp only [List.flatMap_cons, apply_append, apply_scale, ih, applyColumn]

private theorem coefficients_eq (xs : Column) (i : Fin 24) :
    CoinvariantModel.coefficients xs i = applyColumn (fun j => if i = j then 1 else 0) xs := rfl

private theorem apply_sum (v : Fin 24 → ℤ) (xs : Column) :
    applyColumn v xs = ∑ j, CoinvariantModel.coefficients xs j * v j := by
  induction xs with
  | nil => simp [applyColumn, coefficients_eq]
  | cons p xs ih =>
    obtain ⟨i, c⟩ := p
    simp only [coefficients_eq] at *
    simp only [applyColumn, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

private theorem mat_add (A B : Columns) : mat (cadd A B) = mat A + mat B := by
  ext i j
  exact (by simp only [CoinvariantModel.matrix, cadd, coefficients_eq, apply_append])

private theorem mat_scale (c : ℤ) (A : Columns) : mat (cscale c A) = c • mat A := by
  ext i j
  simp only [CoinvariantModel.matrix, cscale, coefficients_eq, apply_scale, Matrix.smul_apply,
    zsmul_eq_mul]

private theorem mat_mul (A B : Columns) : mat (cmul A B) = mat A * mat B := by
  ext i j
  change CoinvariantModel.coefficients (cmul A B j) i = _
  rw [coefficients_eq, cmul, apply_flatMap, apply_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← coefficients_eq]
    exact mul_comm _ _

private theorem mat_one : mat cone = 1 := by
  ext i j
  simp [CoinvariantModel.matrix, coefficients_eq, cone, applyColumn, Matrix.one_apply]

private theorem mat_pow (A : Columns) (n : Nat) : mat (cpow A n) = mat A ^ n := by
  induction n with
  | zero => simp [cpow, mat_one]
  | succ n h => rw [cpow, mat_mul, h, pow_succ]

private abbrev C := CoinvariantModel.reflectionColumn
private abbrev D := CoinvariantModel.dotColumn
private def c13 := cmul (cmul (C 0) (C 1)) (C 0)
private def c24 := cmul (cmul (C 1) (C 2)) (C 1)
private def c14 := cmul (cmul (C 0) c24) (C 0)
private def cJ3 := cadd c13 (C 1)
private def cJ4 := cadd (cadd c14 c24) (C 2)

private def cT := cmul (cmul (cadd cone (cscale (-1) (C 0)))
  (cadd (cscale 2 cone) (cscale (-1) cJ3))) (cadd cJ4 (cscale 3 cone))
private def cR := cmul (cmul (cadd cone (C 0)) (cadd (cscale 2 cone) cJ3))
  (cadd (cscale 3 cone) (cscale (-1) cJ4))
private def cS := cmul (cmul (cadd cone (C 0)) (cadd (cscale 2 cone) (cscale (-1) cJ3)))
  (cadd (cscale 4 cone) (cscale (-1) (cpow cJ4 2)))

private abbrev Exp := Fin 2 × Fin 3 × Fin 4

private def cMonomial (a : Exp) : Columns :=
  cmul (cmul (cpow (D 1) a.1.val) (cpow (D 2) a.2.1.val)) (cpow (D 3) a.2.2.val)

private def cSandwich (a : Exp) : Columns := cmul (cmul cT (cMonomial a)) cR
private def cTarget : Columns := cmul (cmul (cmul (cmul cT (D 0)) cS) (D 0)) cR

private def rowIndex : Fin 5 → Fin 24 := ![0, 0, 0, 1, 1]
private def colIndex : Fin 5 → Fin 24 := ![1, 2, 3, 1, 2]

private def rowsInt (a : Exp) (j : Fin 5) : ℤ :=
  if a.1 = 1 ∧ a.2.1 = 2 then
    ![![144, -96, 0, 384, -192], ![0, -24, 0, 144, -240],
      ![-24, 0, 0, -144, 0], ![-36, 24, -6, -216, 144]] a.2.2 j
  else 0

-- (17) and (18): perform only the selected column computations from §3.3.
-- mat_mul gives sparse composition exactly the matrix multiplication order.
-- Both minus signs from x₁ cancel, and the denominators are 24² and 24³.
private theorem row_check (a : Exp) (j : Fin 5) :
    mat (cSandwich a) (rowIndex j) (colIndex j) = rowsInt a j := by
  obtain ⟨a,b,c⟩ := a
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> decide +kernel

private def targetInt : Fin 5 → ℤ := ![576, -576, 0, 1152, -1152]

private theorem target_check (j : Fin 5) :
    mat cTarget (rowIndex j) (colIndex j) = targetInt j := by
  fin_cases j <;> decide +kernel

end SeminormalCertificate
