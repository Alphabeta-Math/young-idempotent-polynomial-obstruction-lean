import Proofs.CoinvariantModel
import Proofs.CyclicCommutantSpanning
import Proofs.TableauRowColumnStabilizers
import Proofs.DominanceOnPartitions
import Proofs.DegenerateAffineHeckeAlgebra

set_option maxHeartbeats 2000000
namespace RowColumnCertificate
open scoped BigOperators
noncomputable section

/- Manuscript §3, (19)–(20). The registered CoinvariantModel columns
   already give the dot and reflection operators in the actual quotient.
   Use the same sparse composition argument as that supplier, with
   selected columns only in the finite check. -/
section
open CoinvariantModel

private def combination {M : Type*} [AddCommGroup M] (v : Fin 24 → M) :
    Column → M
  | [] => 0
  | (k, c) :: xs => c • v k + combination v xs

private theorem coefficients_eq (xs : Column) (k : Fin 24) :
    coefficients xs k = combination (fun l => if k = l then (1 : ℤ) else 0) xs := rfl

private theorem combination_eq_sum {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (xs : Column) :
    combination v xs = ∑ k, coefficients xs k • v k := by
  induction xs with
  | nil => simp [combination, coefficients_eq]
  | cons p xs ih =>
    obtain ⟨l, c⟩ := p
    change c • v l + combination v xs =
      ∑ k, ((c • (if k = l then 1 else 0) : ℤ) + coefficients xs k) • v k
    rw [ih]
    simp [ite_smul, add_zsmul, Finset.sum_add_distrib]

private def colScale (c : ℤ) (xs : Column) : Column :=
  xs.map fun (k, d) => (k, c * d)

private theorem combination_append {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (xs ys : Column) :
    combination v (xs ++ ys) = combination v xs + combination v ys := by
  induction xs with
  | nil => simp [combination]
  | cons p xs ih =>
    rcases p with ⟨k, c⟩
    simp [combination, ih, add_assoc]

private theorem combination_scale {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (c : ℤ) (xs : Column) :
    combination v (colScale c xs) = c • combination v xs := by
  induction xs with
  | nil => simp [colScale, combination]
  | cons p xs ih =>
    rcases p with ⟨k, d⟩
    simp [colScale, combination, mul_smul, smul_add, ← ih]

private def cmul (A B : ColumnMatrix) : ColumnMatrix := fun j =>
  (B j).flatMap fun (k, c) => colScale c (A k)

private theorem combination_mul {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (A : ColumnMatrix) (xs : Column) :
    combination v (xs.flatMap fun (k, c) => colScale c (A k)) =
      combination (fun k => combination v (A k)) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, c⟩
    simp only [List.flatMap_cons, combination_append, combination_scale, ih, combination]

private def cadd (A B : ColumnMatrix) : ColumnMatrix := fun j => A j ++ B j
private def cneg (A : ColumnMatrix) : ColumnMatrix := fun j => colScale (-1) (A j)
private def cone : ColumnMatrix := fun j => [(j, 1)]

private def cpow (A : ColumnMatrix) : Nat → ColumnMatrix
  | 0 => cone
  | n + 1 => cmul (cpow A n) A

private theorem matrix_mul (A B : ColumnMatrix) : matrix (cmul A B) = matrix A * matrix B := by
  ext i j
  change combination (fun l => if i = l then (1 : ℤ) else 0)
    ((B j).flatMap fun (l, c) => colScale c (A l)) = _
  rw [Matrix.mul_apply, combination_mul, combination_eq_sum]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem matrix_add (A B : ColumnMatrix) : matrix (cadd A B) = matrix A + matrix B := by
  ext i j
  exact combination_append (M := ℤ) _ _ _

private theorem matrix_neg (A : ColumnMatrix) : matrix (cneg A) = -matrix A := by
  ext i j
  change combination _ (colScale (-1) (A j)) = -combination _ (A j)
  rw [combination_scale, neg_one_zsmul]

private theorem matrix_one : matrix cone = 1 := by
  ext i j
  simp [matrix, cone, coefficients_eq, combination, Matrix.one_apply]

private theorem matrix_pow (A : ColumnMatrix) (n : Nat) : matrix (cpow A n) = matrix A ^ n := by
  induction n with
  | zero => simp [cpow, matrix_one]
  | succ n ih => rw [cpow, matrix_mul, ih, pow_succ]

end

section
open CoinvariantModel
local infixl:70 " *ᶜ " => cmul
local infixl:65 " +ᶜ " => cadd

private def csub (a b : ColumnMatrix) : ColumnMatrix := a +ᶜ cneg b
local infixl:65 " -ᶜ " => csub

private theorem matrix_sub (a b : ColumnMatrix) :
    matrix (a -ᶜ b) = matrix a - matrix b := by
  rw [csub, matrix_add, matrix_neg, sub_eq_add_neg]

private abbrev sC := reflectionColumn
private abbrev zC := dotColumn
private def tC : ColumnMatrix := sC 0 *ᶜ sC 1 *ᶜ sC 2 *ᶜ sC 1 *ᶜ sC 0
private def aC : ColumnMatrix :=
  cone -ᶜ sC 0 -ᶜ sC 1 +ᶜ (sC 0 *ᶜ sC 1) +ᶜ (sC 1 *ᶜ sC 0) -ᶜ (sC 0 *ᶜ sC 1 *ᶜ sC 0)
private def bC : ColumnMatrix :=
  cone +ᶜ sC 0 +ᶜ sC 1 +ᶜ (sC 0 *ᶜ sC 1) +ᶜ (sC 1 *ᶜ sC 0) +ᶜ (sC 0 *ᶜ sC 1 *ᶜ sC 0)

private def tNumerator : ColumnMatrix := (cone +ᶜ tC) *ᶜ aC
private def rNumerator : ColumnMatrix := bC *ᶜ (cone -ᶜ tC)
private def sNumerator : ColumnMatrix :=
  (cone +ᶜ sC 0) *ᶜ (cone +ᶜ sC 2) *ᶜ (cone -ᶜ (sC 0 *ᶜ sC 1 *ᶜ sC 0)) *ᶜ
    (cone -ᶜ (sC 1 *ᶜ sC 2 *ᶜ sC 1))

private def mC (k : Fin 24) : ColumnMatrix :=
  let (a, b, c) := exponents k
  cpow (zC 1) a.val *ᶜ cpow (zC 2) b.val *ᶜ cpow (zC 3) c.val

private def lNumerator (k : Fin 24) : ColumnMatrix := tNumerator *ᶜ mC k *ᶜ rNumerator
private def wNumerator : ColumnMatrix := tNumerator *ᶜ zC 0 *ᶜ sNumerator *ᶜ zC 0 *ᶜ rNumerator

private abbrev outIndex : Fin 5 → Fin 24 := ![0, 0, 0, 1, 1]
private abbrev inIndex : Fin 5 → Fin 24 := ![1, 2, 3, 1, 2]
private def selected (a : ColumnMatrix) (j : Fin 5) : ℤ := coefficients (a (inIndex j)) (outIndex j)

private def tableNumerator : Fin 4 → Fin 5 → ℤ :=
  ![![16, -8, -4, 32, 0], ![-4, 0, -2, 8, -24], ![4, -8, 2, 8, -32], ![-12, 8, -2, -60, 40]]
private def targetNumerator : Fin 5 → ℤ := ![96, -96, 0, 192, -192]

/- (14)–(15), with denominators 8·8 and 8·12·8 respectively.
   Retain the five specified entries for each Artin monomial. The kernel
   computes the integer entries from the checked generator columns. -/
set_option maxRecDepth 40000 in
private theorem lNumerator_check (k : Fin 24) : ∀ j : Fin 5,
    selected (lNumerator k) j =
      if (exponents k).1 = 1 ∧ (exponents k).2.1 = 2 then tableNumerator (exponents k).2.2 j else 0 := by
  fin_cases k <;> decide +kernel

set_option maxRecDepth 40000 in
private theorem wNumerator_check : ∀ j : Fin 5,
    selected wNumerator j = targetNumerator j := by
  decide +kernel

end

end
end RowColumnCertificate
