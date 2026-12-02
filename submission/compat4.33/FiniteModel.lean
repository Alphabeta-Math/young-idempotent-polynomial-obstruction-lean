import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/- Compatibility extraction of the verified native finite matrix model.
   Source Proofs/CoinvariantModel.lean SHA256 c6104ce940642a7458c38bf5f6970448432a90941ed0b310eb2bfce24b77a849.
   Actual quotient-basis/divided-difference claims are deliberately not ported;
   the seven-relator representation and cyclic matrix checks suffice here. -/

namespace CompatFiniteModel
noncomputable section
open scoped BigOperators

abbrev lo (i : Fin 3) : Fin 4 := Fin.castSucc i
abbrev hi (i : Fin 3) : Fin 4 := Fin.succ i

def exponents : Fin 24 ≃ (Fin 2 × Fin 3 × Fin 4) :=
  Equiv.trans (Equiv.symm (finProdFinEquiv : (Fin 2 × Fin 12) ≃ Fin 24))
    (Equiv.prodCongr (Equiv.refl (Fin 2))
      (Equiv.symm (finProdFinEquiv : (Fin 3 × Fin 4) ≃ Fin 12)))

def artin {A : Type*} [Monoid A] (x y w : A) (k : Fin 24) : A :=
  let (a, b, c) := exponents k
  x ^ a.val * y ^ b.val * w ^ c.val

abbrev swap (i : Fin 3) : Equiv.Perm (Fin 4) :=
  Equiv.swap (Fin.castSucc i) (Fin.succ i)

abbrev Column := List (Fin 24 × ℤ)

def dotColumn (i : Fin 4) (k : Fin 24) : Column :=
  match i.val, k.val with
  | 0, 0 => [(1, -1), (4, -1), (12, -1)]
  | 0, 1 => [(2, -1), (5, -1), (13, -1)]
  | 0, 2 => [(3, -1), (6, -1), (14, -1)]
  | 0, 3 => [(7, -1), (15, -1)]
  | 0, 4 => [(5, -1), (8, -1), (16, -1)]
  | 0, 5 => [(6, -1), (9, -1), (17, -1)]
  | 0, 6 => [(7, -1), (10, -1), (18, -1)]
  | 0, 7 => [(11, -1), (19, -1)]
  | 0, 8 => [(3, 1), (6, 1), (20, -1)]
  | 0, 9 => [(7, 1), (21, -1)]
  | 0, 10 => [(22, -1)]
  | 0, 11 => [(23, -1)]
  | 0, 12 => [(2, 1), (5, 1), (8, 1)]
  | 0, 13 => [(3, 1), (6, 1), (9, 1)]
  | 0, 14 => [(7, 1), (10, 1)]
  | 0, 15 => [(11, 1)]
  | 0, 16 => [(3, -1)]
  | 0, 20 => [(7, -1)]
  | 1, 0 => [(12, 1)]
  | 1, 1 => [(13, 1)]
  | 1, 2 => [(14, 1)]
  | 1, 3 => [(15, 1)]
  | 1, 4 => [(16, 1)]
  | 1, 5 => [(17, 1)]
  | 1, 6 => [(18, 1)]
  | 1, 7 => [(19, 1)]
  | 1, 8 => [(20, 1)]
  | 1, 9 => [(21, 1)]
  | 1, 10 => [(22, 1)]
  | 1, 11 => [(23, 1)]
  | 1, 12 => [(2, -1), (5, -1), (8, -1), (13, -1), (16, -1)]
  | 1, 13 => [(3, -1), (6, -1), (9, -1), (14, -1), (17, -1)]
  | 1, 14 => [(7, -1), (10, -1), (15, -1), (18, -1)]
  | 1, 15 => [(11, -1), (19, -1)]
  | 1, 16 => [(3, 1), (17, -1), (20, -1)]
  | 1, 17 => [(18, -1), (21, -1)]
  | 1, 18 => [(19, -1), (22, -1)]
  | 1, 19 => [(23, -1)]
  | 1, 20 => [(7, 1), (15, 1), (18, 1)]
  | 1, 21 => [(19, 1)]
  | 2, 0 => [(4, 1)]
  | 2, 1 => [(5, 1)]
  | 2, 2 => [(6, 1)]
  | 2, 3 => [(7, 1)]
  | 2, 4 => [(8, 1)]
  | 2, 5 => [(9, 1)]
  | 2, 6 => [(10, 1)]
  | 2, 7 => [(11, 1)]
  | 2, 8 => [(3, -1), (6, -1), (9, -1)]
  | 2, 9 => [(7, -1), (10, -1)]
  | 2, 10 => [(11, -1)]
  | 2, 12 => [(16, 1)]
  | 2, 13 => [(17, 1)]
  | 2, 14 => [(18, 1)]
  | 2, 15 => [(19, 1)]
  | 2, 16 => [(20, 1)]
  | 2, 17 => [(21, 1)]
  | 2, 18 => [(22, 1)]
  | 2, 19 => [(23, 1)]
  | 2, 20 => [(15, -1), (18, -1), (21, -1)]
  | 2, 21 => [(19, -1), (22, -1)]
  | 2, 22 => [(23, -1)]
  | 3, 0 => [(1, 1)]
  | 3, 1 => [(2, 1)]
  | 3, 2 => [(3, 1)]
  | 3, 4 => [(5, 1)]
  | 3, 5 => [(6, 1)]
  | 3, 6 => [(7, 1)]
  | 3, 8 => [(9, 1)]
  | 3, 9 => [(10, 1)]
  | 3, 10 => [(11, 1)]
  | 3, 12 => [(13, 1)]
  | 3, 13 => [(14, 1)]
  | 3, 14 => [(15, 1)]
  | 3, 16 => [(17, 1)]
  | 3, 17 => [(18, 1)]
  | 3, 18 => [(19, 1)]
  | 3, 20 => [(21, 1)]
  | 3, 21 => [(22, 1)]
  | 3, 22 => [(23, 1)]
  | _, _ => []

def reflectionColumn (i : Fin 3) (k : Fin 24) : Column :=
  match i.val, k.val with
  | 0, 0 => [(0, 1)]
  | 0, 1 => [(1, 1)]
  | 0, 2 => [(2, 1)]
  | 0, 3 => [(3, 1)]
  | 0, 4 => [(4, 1)]
  | 0, 5 => [(5, 1)]
  | 0, 6 => [(6, 1)]
  | 0, 7 => [(7, 1)]
  | 0, 8 => [(8, 1)]
  | 0, 9 => [(9, 1)]
  | 0, 10 => [(10, 1)]
  | 0, 11 => [(11, 1)]
  | 0, 12 => [(0, -1), (1, -1), (4, -1), (12, -1)]
  | 0, 13 => [(1, -1), (2, -1), (5, -1), (13, -1)]
  | 0, 14 => [(2, -1), (3, -1), (6, -1), (14, -1)]
  | 0, 15 => [(3, -1), (7, -1), (15, -1)]
  | 0, 16 => [(4, -1), (5, -1), (8, -1), (16, -1)]
  | 0, 17 => [(5, -1), (6, -1), (9, -1), (17, -1)]
  | 0, 18 => [(6, -1), (7, -1), (10, -1), (18, -1)]
  | 0, 19 => [(7, -1), (11, -1), (19, -1)]
  | 0, 20 => [(3, 1), (6, 1), (8, -1), (20, -1)]
  | 0, 21 => [(7, 1), (9, -1), (21, -1)]
  | 0, 22 => [(10, -1), (22, -1)]
  | 0, 23 => [(11, -1), (23, -1)]
  | 1, 0 => [(0, 1)]
  | 1, 1 => [(1, 1)]
  | 1, 2 => [(2, 1)]
  | 1, 3 => [(3, 1)]
  | 1, 4 => [(0, -1), (12, 1)]
  | 1, 5 => [(1, -1), (13, 1)]
  | 1, 6 => [(2, -1), (14, 1)]
  | 1, 7 => [(3, -1), (15, 1)]
  | 1, 8 => [(2, -1), (4, -1), (5, -1), (8, -1), (12, -1), (13, -1), (16, -1)]
  | 1, 9 => [(3, -1), (5, -1), (6, -1), (9, -1), (13, -1), (14, -1), (17, -1)]
  | 1, 10 => [(6, -1), (7, -1), (10, -1), (14, -1), (15, -1), (18, -1)]
  | 1, 11 => [(7, -1), (11, -1), (15, -1), (19, -1)]
  | 1, 12 => [(0, 1), (4, 1)]
  | 1, 13 => [(1, 1), (5, 1)]
  | 1, 14 => [(2, 1), (6, 1)]
  | 1, 15 => [(3, 1), (7, 1)]
  | 1, 16 => [(16, 1)]
  | 1, 17 => [(17, 1)]
  | 1, 18 => [(18, 1)]
  | 1, 19 => [(19, 1)]
  | 1, 20 => [(3, 1), (16, -1), (17, -1), (20, -1)]
  | 1, 21 => [(17, -1), (18, -1), (21, -1)]
  | 1, 22 => [(18, -1), (19, -1), (22, -1)]
  | 1, 23 => [(19, -1), (23, -1)]
  | 2, 0 => [(0, 1)]
  | 2, 1 => [(0, -1), (4, 1)]
  | 2, 2 => [(1, -1), (4, -1), (8, 1)]
  | 2, 3 => [(2, -1), (3, -1), (5, -1), (6, -1), (8, -1), (9, -1)]
  | 2, 4 => [(0, 1), (1, 1)]
  | 2, 5 => [(5, 1)]
  | 2, 6 => [(5, -1), (9, 1)]
  | 2, 7 => [(6, -1), (7, -1), (9, -1), (10, -1)]
  | 2, 8 => [(1, 1), (2, 1), (4, 1)]
  | 2, 9 => [(5, 1), (6, 1)]
  | 2, 10 => [(10, 1)]
  | 2, 11 => [(10, -1), (11, -1)]
  | 2, 12 => [(12, 1)]
  | 2, 13 => [(12, -1), (16, 1)]
  | 2, 14 => [(13, -1), (16, -1), (20, 1)]
  | 2, 15 => [(14, -1), (15, -1), (17, -1), (18, -1), (20, -1), (21, -1)]
  | 2, 16 => [(12, 1), (13, 1)]
  | 2, 17 => [(17, 1)]
  | 2, 18 => [(17, -1), (21, 1)]
  | 2, 19 => [(18, -1), (19, -1), (21, -1), (22, -1)]
  | 2, 20 => [(13, 1), (14, 1), (16, 1)]
  | 2, 21 => [(17, 1), (18, 1)]
  | 2, 22 => [(22, 1)]
  | 2, 23 => [(22, -1), (23, -1)]
  | _, _ => []


def combination {M : Type*} [AddCommGroup M] (v : Fin 24 → M) :
    Column → M
  | [] => 0
  | (k, c) :: xs => c • v k + combination v xs

def coefficients (xs : Column) (k : Fin 24) : ℤ :=
  combination (fun l => if k = l then 1 else 0) xs

theorem combination_eq_sum {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (xs : Column) :
    combination v xs = ∑ k, coefficients xs k • v k := by
  induction xs with
  | nil => simp [combination, coefficients]
  | cons p xs ih =>
    obtain ⟨l, c⟩ := p
    change c • v l + combination v xs =
      ∑ k, ((c • (if k = l then 1 else 0) : ℤ) + coefficients xs k) • v k
    rw [ih]
    simp [ite_smul, add_zsmul, Finset.sum_add_distrib]

abbrev ColumnMatrix := Fin 24 → Column

def colScale (c : ℤ) (xs : Column) : Column :=
  xs.map fun (k, d) => (k, c * d)

theorem combination_append {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (xs ys : Column) :
    combination v (xs ++ ys) = combination v xs + combination v ys := by
  induction xs with
  | nil => simp [combination]
  | cons p xs ih =>
    rcases p with ⟨k, c⟩
    simp [combination, ih, add_assoc]

theorem combination_scale {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (c : ℤ) (xs : Column) :
    combination v (colScale c xs) = c • combination v xs := by
  induction xs with
  | nil => simp [colScale, combination]
  | cons p xs ih =>
    rcases p with ⟨k, d⟩
    simp [colScale, combination, mul_smul, smul_add, ← ih]

def cmul (A B : ColumnMatrix) : ColumnMatrix := fun j =>
  (B j).flatMap fun (k, c) => colScale c (A k)

theorem combination_mul {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (A : ColumnMatrix) (xs : Column) :
    combination v (xs.flatMap fun (k, c) => colScale c (A k)) =
      combination (fun k => combination v (A k)) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, c⟩
    simp only [List.flatMap_cons, combination_append, combination_scale, ih, combination]

def cadd (A B : ColumnMatrix) : ColumnMatrix := fun j => A j ++ B j
def cneg (A : ColumnMatrix) : ColumnMatrix := fun j => colScale (-1) (A j)
def cone : ColumnMatrix := fun j => [(j, 1)]
def czero : ColumnMatrix := fun _ => []

def cpow (A : ColumnMatrix) : Nat → ColumnMatrix
  | 0 => cone
  | n + 1 => cmul (cpow A n) A

def matrix (A : ColumnMatrix) : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j => coefficients (A j) i

theorem matrix_mul (A B : ColumnMatrix) : matrix (cmul A B) = matrix A * matrix B := by
  ext i j
  change combination (fun l => if i = l then 1 else 0)
    ((B j).flatMap fun (l, c) => colScale c (A l)) = _
  rw [Matrix.mul_apply, combination_mul, combination_eq_sum]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem matrix_add (A B : ColumnMatrix) : matrix (cadd A B) = matrix A + matrix B := by
  ext i j
  exact combination_append _ _ _

theorem matrix_neg (A : ColumnMatrix) : matrix (cneg A) = -matrix A := by
  ext i j
  change combination _ (colScale (-1) (A j)) = -combination _ (A j)
  rw [combination_scale, neg_one_zsmul]

theorem matrix_one : matrix cone = 1 := by
  ext i j
  simp [matrix, cone, coefficients, combination, Matrix.one_apply]

theorem matrix_zero : matrix czero = 0 := rfl

theorem matrix_pow (A : ColumnMatrix) (n : Nat) : matrix (cpow A n) = matrix A ^ n := by
  induction n with
  | zero => simp [cpow, matrix_one]
  | succ n ih => rw [cpow, matrix_mul, ih, pow_succ]

abbrev dotMatrix (i : Fin 4) : Matrix (Fin 24) (Fin 24) ℤ := matrix (dotColumn i)
abbrev reflectionMatrix (i : Fin 3) : Matrix (Fin 24) (Fin 24) ℤ := matrix (reflectionColumn i)

theorem eq_matrix_of_check {A B : ColumnMatrix}
    (h : ∀ i j, coefficients (A j) i = coefficients (B j) i) : matrix A = matrix B :=
  funext fun i => funext (h i)

theorem dot_commute_check (i j : Fin 4) :
    dotMatrix i * dotMatrix j = dotMatrix j * dotMatrix i := by
  simp only [← matrix_mul]
  apply eq_matrix_of_check
  fin_cases i <;> fin_cases j <;> decide +kernel


def monomialColumns (k : Fin 24) : ColumnMatrix :=
  let (a, b, c) := exponents k
  cmul (cmul (cpow (dotColumn 1) a.val) (cpow (dotColumn 2) b.val))
    (cpow (dotColumn 3) c.val)

theorem cyclic_check (k j : Fin 24) :
    matrix (monomialColumns k) j 0 = if j = k then 1 else 0 := by
  change coefficients (monomialColumns k 0) j = _
  revert k j
  decide +kernel

theorem reflection_square_check (i : Fin 3) : reflectionMatrix i ^ 2 = 1 := by
  simp only [pow_two, ← matrix_mul, ← matrix_one]
  apply eq_matrix_of_check
  fin_cases i <;> decide +kernel

theorem reflection_braid_check (i j : Fin 3) (h : j.val = i.val + 1) :
    reflectionMatrix i * reflectionMatrix j * reflectionMatrix i =
      reflectionMatrix j * reflectionMatrix i * reflectionMatrix j := by
  simp only [← matrix_mul]
  apply eq_matrix_of_check
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ (_ = _)) h) | decide +kernel

theorem reflection_far_check (i j : Fin 3)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    reflectionMatrix i * reflectionMatrix j = reflectionMatrix j * reflectionMatrix i := by
  simp only [← matrix_mul]
  apply eq_matrix_of_check
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ (_ ∨ _)) h) | decide +kernel

theorem far_mixed_check (i : Fin 3) (j : Fin 4) (hlo : j ≠ lo i) (hhi : j ≠ hi i) :
    reflectionMatrix i * (-dotMatrix j) = (-dotMatrix j) * reflectionMatrix i := by
  simp only [← matrix_neg, ← matrix_mul]
  apply eq_matrix_of_check
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; exact hlo (by decide)) | (exfalso; exact hhi (by decide)) | decide +kernel

theorem hi_mixed_check (i : Fin 3) :
    reflectionMatrix i * (-dotMatrix (hi i)) - (-dotMatrix (lo i)) * reflectionMatrix i = 1 := by
  simp only [sub_eq_add_neg, ← matrix_neg, ← matrix_mul, ← matrix_add, ← matrix_one]
  apply eq_matrix_of_check
  fin_cases i <;> decide +kernel

theorem lo_mixed_check (i : Fin 3) :
    (-dotMatrix (hi i)) * reflectionMatrix i - reflectionMatrix i * (-dotMatrix (lo i)) = 1 := by
  simp only [sub_eq_add_neg, ← matrix_neg, ← matrix_mul, ← matrix_add, ← matrix_one]
  apply eq_matrix_of_check
  fin_cases i <;> decide +kernel



end
end CompatFiniteModel
