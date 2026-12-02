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
private def sLeft := cone +ᶜ sC 0
private def sNext := cone +ᶜ sC 2
private def sPrev := cone -ᶜ (sC 0 *ᶜ sC 1 *ᶜ sC 0)
private def sRight := cone -ᶜ (sC 1 *ᶜ sC 2 *ᶜ sC 1)
private def sNumerator : ColumnMatrix := sLeft *ᶜ sNext *ᶜ sPrev *ᶜ sRight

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


private def act (A : ColumnMatrix) (xs : Column) : Column :=
  xs.flatMap fun (k, c) => colScale c (A k)

private theorem combine_act (v : Fin 24 → ℤ) (A : ColumnMatrix) (xs : Column) :
    combination v (act A xs) = combination (fun k => combination v (A k)) xs :=
  combination_mul v A xs

private theorem combine_act_mul (v : Fin 24 → ℤ) (A B : ColumnMatrix) (xs : Column) :
    combination v (act (A *ᶜ B) xs) = combination v (act A (act B xs)) := by
  simp only [combine_act]
  rfl

private theorem coeff_cmul (A B : ColumnMatrix) (i k : Fin 24) :
    coefficients ((A *ᶜ B) k) i = combination (fun l => coefficients (A l) i) (B k) :=
  combination_mul _ _ _

private abbrev SameCoefficients (xs ys : Column) : Prop :=
  ∀ i : Fin 24, coefficients xs i = coefficients ys i

private theorem combine_congr (v : Fin 24 → ℤ) {xs ys : Column} (h : SameCoefficients xs ys) :
    combination v xs = combination v ys := by
  simp only [combination_eq_sum, h]

/- The sparse intermediate columns below retain their full 24 coefficients.
   Recording them at each factor prevents the raw list expansion from
   repeating terms that cancel. Each replacement is proved by the kernel. -/
private def rInput : Fin 5 → Column :=
  ![[(0, 12), (1, 8)],
    [(0, -8), (2, 8)],
    [(0, 2), (3, 8)],
    [(0, 12), (1, 8)],
    [(0, -8), (2, 8)]]
private def tOutput (j : Fin 5) (k : Fin 24) : ℤ :=
  let row0 : Fin 4 → ℤ := ![2, -1, 1, -1]
  let row1 : Fin 4 → ℤ := ![4, -2, 4, -5]
  if h : 20 ≤ k.val then
    (if outIndex j = 0 then row0 else row1) ⟨k.val - 20, by omega⟩
  else 0

private def mid1 : Fin 5 → Column :=
  ![[(1, -16), (2, -16), (4, -16), (5, -16), (8, -8), (12, -16), (13, -8)],
    [(1, 8), (2, 8), (3, -8), (4, 8), (6, -8), (8, 8), (12, 8), (13, -8), (14, -16), (16, -8), (17, -8), (20, -8)],
    [(5, 8), (6, 8), (7, -8), (9, 8), (10, 8), (13, 8), (14, 8), (15, -8), (16, 8), (17, 16), (18, 8), (20, 8), (21, 8)],
    [(1, -16), (2, -16), (4, -16), (5, -16), (8, -8), (12, -16), (13, -8)],
    [(1, 8), (2, 8), (3, -8), (4, 8), (6, -8), (8, 8), (12, 8), (13, -8), (14, -16), (16, -8), (17, -8), (20, -8)]]
private def mid2 : Fin 5 → Column :=
  ![[(0, -24), (1, -32), (2, -16), (4, -24), (5, -24), (8, -8), (12, -8), (13, -8), (16, 8)],
    [(0, 8), (1, -8), (2, -16), (5, -16), (6, -16), (12, -8), (13, -16), (14, -16), (16, -32), (17, -16), (20, -16)],
    [(1, 8), (3, -32), (4, 8), (5, 24), (6, 8), (7, -24), (8, 8), (9, 16), (10, 8), (12, 8), (13, 16), (14, 8), (15, -8), (16, 24), (17, 32), (18, 8), (20, 16), (21, 16)],
    [(0, -24), (1, -32), (2, -16), (4, -24), (5, -24), (8, -8), (12, -8), (13, -8), (16, 8)],
    [(0, 8), (1, -8), (2, -16), (5, -16), (6, -16), (12, -8), (13, -16), (14, -16), (16, -32), (17, -16), (20, -16)]]
private def mid3 : Fin 5 → Column :=
  ![[(0, -40), (1, -48), (2, -24), (4, -48), (5, -48), (8, -24)],
    [(0, 24), (1, 8), (2, -16), (4, 8), (5, -16), (6, -16), (8, -16), (9, -16), (12, -32), (13, -48), (14, -32), (16, -48), (17, -32), (20, -32)],
    [(1, 24), (2, 40), (4, 24), (5, 88), (6, 80), (8, 40), (9, 80), (10, 40), (12, 24), (13, 48), (14, 32), (16, 48), (17, 80), (18, 32), (20, 32), (21, 32)],
    [(0, -40), (1, -48), (2, -24), (4, -48), (5, -48), (8, -24)],
    [(0, 24), (1, 8), (2, -16), (4, 8), (5, -16), (6, -16), (8, -16), (9, -16), (12, -32), (13, -48), (14, -32), (16, -48), (17, -32), (20, -32)]]
private def mid4 : Fin 5 → Column :=
  ![[(0, -80), (1, -96), (2, -48), (4, -96), (5, -96), (8, -48)],
    [(0, 80), (1, 96), (2, 48), (4, 96), (5, 96), (8, 48)],
    [(0, -24), (1, -24), (4, -24), (6, 48), (9, 48), (10, 48)],
    [(0, -80), (1, -96), (2, -48), (4, -96), (5, -96), (8, -48)],
    [(0, 80), (1, 96), (2, 48), (4, 96), (5, 96), (8, 48)]]

set_option maxRecDepth 10000 in
private theorem rInput_check (j : Fin 5) : SameCoefficients (rNumerator (inIndex j)) (rInput j) := by
  fin_cases j <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem tOutput_check (j : Fin 5) (k : Fin 24) :
    coefficients (tNumerator k) (outIndex j) = tOutput j k := by
  have onlyTwo : outIndex j = 0 ∨ outIndex j = 1 := by
    exact (by decide : ∀ i : Fin 5, outIndex i = 0 ∨ outIndex i = 1) j
  rcases onlyTwo with h | h
  · have checked (k : Fin 24) : coefficients (tNumerator k) 0 = tOutput 0 k := by
      fin_cases k <;> decide +kernel
    simpa only [tOutput, h, if_pos rfl] using checked k
  · have checked (k : Fin 24) : coefficients (tNumerator k) 1 = tOutput 3 k := by
      fin_cases k <;> decide +kernel
    simpa only [tOutput, h, Fin.reduceEq, if_false] using checked k

set_option maxRecDepth 10000 in
private theorem mid1_check (j : Fin 5) : SameCoefficients
    (act sRight (act (zC 0) (rInput j))) (mid1 j) := by
  fin_cases j <;> decide +kernel

private theorem mid2_check (j : Fin 5) : SameCoefficients (act sPrev (mid1 j)) (mid2 j) := by
  fin_cases j <;> decide +kernel

private theorem mid3_check (j : Fin 5) : SameCoefficients (act sNext (mid2 j)) (mid3 j) := by
  fin_cases j <;> decide +kernel

private theorem mid4_check (j : Fin 5) : SameCoefficients (act sLeft (mid3 j)) (mid4 j) := by
  fin_cases j <;> decide +kernel

/- (14)–(15), with denominators 8·8 and 8·12·8 respectively. -/
set_option maxRecDepth 10000 in
private theorem lNumerator_check (k : Fin 24) (j : Fin 5) :
    selected (lNumerator k) j =
      if (exponents k).1 = 1 ∧ (exponents k).2.1 = 2 then tableNumerator (exponents k).2.2 j else 0 := by
  simp only [selected, lNumerator, coeff_cmul, tOutput_check]
  rw [combine_congr _ (rInput_check j)]
  revert j
  fin_cases k <;> decide +kernel

set_option maxRecDepth 10000 in
private theorem wNumerator_check (j : Fin 5) : selected wNumerator j = targetNumerator j := by
  simp only [selected, wNumerator, coeff_cmul, tOutput_check]
  rw [combine_congr _ (rInput_check j)]
  calc
    _ = combination (tOutput j) (act (zC 0) (act sNumerator (act (zC 0) (rInput j)))) := by
      simp only [combine_act]
    _ = combination (tOutput j) (act (zC 0) (mid4 j)) := by
      simp only [sNumerator, combine_act_mul]
      simp only [combine_act]
      rw [combine_congr _ (mid1_check j), combine_act, combine_congr _ (mid2_check j),
        combine_act, combine_congr _ (mid3_check j), combine_act, combine_congr _ (mid4_check j)]
    _ = _ := by fin_cases j <;> decide +kernel

end

end
end RowColumnCertificate
