/- Exact compatibility proof for Fan Zhou, MathOverflow469530.
Adapted from Ian Xiao's verified native finite certificate; source bindings in
assembly-manifest.json. Lean4.33.1 / Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Only the frozen problem statement and Mathlib are imported. All certificate
calculations use kernel proofs. The all-degree complex-polynomial span is
proved by the cyclic-commutant lemma and checked sparse integral operators. -/
import OMAStatements.S_mo_469530
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/- BEGIN compatibility source FiniteModel.lean; SHA256 dfaf1381a9599612f849455c5f4b6d3c3e6c431561748fa9ee654dd48f500181 -/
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
/- END FiniteModel.lean -/

/- BEGIN compatibility source SparseCertificate.lean; SHA256 8d68022c64fe4b8c3839b8b368b199b4d8d16c2a62cecbc7ae2752682b48672f -/
/- Sparse exact integer certificate adapted from verified native
 Proofs/RowColumnSeparatingCertificate.lean SHA256 6c88908942d37e73ed1a8d5e91ff131c32a2b6d55a0a05cb854312254d91ac53. -/

namespace CompatSparseCertificate
noncomputable section
open scoped BigOperators

section
open CompatFiniteModel

def combination {M : Type*} [AddCommGroup M] (v : Fin 24 → M) :
    Column → M
  | [] => 0
  | (k, c) :: xs => c • v k + combination v xs

theorem coefficients_eq (xs : Column) (k : Fin 24) :
    coefficients xs k = combination (fun l => if k = l then (1 : ℤ) else 0) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨l, c⟩ := p
    change c • (if k = l then (1 : ℤ) else 0) + coefficients xs k =
      c • (if k = l then (1 : ℤ) else 0) + combination _ xs
    rw [ih]

theorem combination_eq_sum {M : Type*} [AddCommGroup M]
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

def cpow (A : ColumnMatrix) : Nat → ColumnMatrix
  | 0 => cone
  | n + 1 => cmul (cpow A n) A

theorem matrix_mul (A B : ColumnMatrix) : matrix (cmul A B) = matrix A * matrix B := by
  ext i j
  rw [Matrix.mul_apply]
  change coefficients (cmul A B j) i = ∑ k, coefficients (A k) i * coefficients (B j) k
  rw [coefficients_eq, cmul, combination_mul, combination_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Int.zsmul_eq_mul, coefficients_eq (A k) i]
  exact mul_comm _ _

theorem matrix_add (A B : ColumnMatrix) : matrix (cadd A B) = matrix A + matrix B := by
  ext i j
  change coefficients (A j ++ B j) i = coefficients (A j) i + coefficients (B j) i
  simp only [coefficients_eq, combination_append]

theorem matrix_neg (A : ColumnMatrix) : matrix (cneg A) = -matrix A := by
  ext i j
  change coefficients (colScale (-1) (A j)) i = -coefficients (A j) i
  simp only [coefficients_eq, combination_scale, neg_one_zsmul]

theorem matrix_one : matrix cone = 1 := by
  ext i j
  simp [matrix, cone, coefficients_eq, combination, Matrix.one_apply]

theorem matrix_pow (A : ColumnMatrix) (n : Nat) : matrix (cpow A n) = matrix A ^ n := by
  induction n with
  | zero => simp [cpow, matrix_one]
  | succ n ih => rw [cpow, matrix_mul, ih, pow_succ]

end

section
open CompatFiniteModel

def csub (a b : ColumnMatrix) : ColumnMatrix := cadd a (cneg b)

theorem matrix_sub (a b : ColumnMatrix) :
    matrix (csub a b) = matrix a - matrix b := by
  rw [csub, matrix_add, matrix_neg, sub_eq_add_neg]

abbrev sC := reflectionColumn
abbrev zC := dotColumn
def tC : ColumnMatrix := cmul (cmul (cmul (cmul (sC 0) (sC 1)) (sC 2)) (sC 1)) (sC 0)
def aC : ColumnMatrix :=
  csub (cadd (cadd (csub (csub cone (sC 0)) (sC 1)) (cmul (sC 0) (sC 1))) (cmul (sC 1) (sC 0))) (cmul (cmul (sC 0) (sC 1)) (sC 0))
def bC : ColumnMatrix :=
  cadd (cadd (cadd (cadd (cadd cone (sC 0)) (sC 1)) (cmul (sC 0) (sC 1))) (cmul (sC 1) (sC 0))) (cmul (cmul (sC 0) (sC 1)) (sC 0))

def tNumerator : ColumnMatrix := cmul (cadd cone tC) aC
def rNumerator : ColumnMatrix := cmul bC (csub cone tC)
def sLeft := cadd cone (sC 0)
def sNext := cadd cone (sC 2)
def sPrev := csub cone (cmul (cmul (sC 0) (sC 1)) (sC 0))
def sRight := csub cone (cmul (cmul (sC 1) (sC 2)) (sC 1))
def sNumerator : ColumnMatrix := cmul (cmul (cmul sLeft sNext) sPrev) sRight

def mC (k : Fin 24) : ColumnMatrix :=
  let (a, b, c) := exponents k
  cmul (cmul (cpow (zC 1) a.val) (cpow (zC 2) b.val)) (cpow (zC 3) c.val)

def lNumerator (k : Fin 24) : ColumnMatrix := cmul (cmul tNumerator (mC k)) rNumerator
def wNumerator : ColumnMatrix := cmul (cmul (cmul (cmul tNumerator (zC 0)) sNumerator) (zC 0)) rNumerator

abbrev outIndex : Fin 5 → Fin 24 := ![0, 0, 0, 1, 1]
abbrev inIndex : Fin 5 → Fin 24 := ![1, 2, 3, 1, 2]
def selected (a : ColumnMatrix) (j : Fin 5) : ℤ := coefficients (a (inIndex j)) (outIndex j)

def tableNumerator : Fin 4 → Fin 5 → ℤ :=
  ![![16, -8, -4, 32, 0], ![-4, 0, -2, 8, -24], ![4, -8, 2, 8, -32], ![-12, 8, -2, -60, 40]]
def targetNumerator : Fin 5 → ℤ := ![96, -96, 0, 192, -192]


def act (A : ColumnMatrix) (xs : Column) : Column :=
  xs.flatMap fun (k, c) => colScale c (A k)

theorem combine_act (v : Fin 24 → ℤ) (A : ColumnMatrix) (xs : Column) :
    combination v (act A xs) = combination (fun k => combination v (A k)) xs :=
  combination_mul v A xs

theorem combine_act_mul (v : Fin 24 → ℤ) (A B : ColumnMatrix) (xs : Column) :
    combination v (act (cmul A B) xs) = combination v (act A (act B xs)) := by
  rw [combine_act v (cmul A B), combine_act v A, combine_act _ B]
  apply congrArg (fun f => combination f xs)
  funext k
  exact combination_mul v A (B k)

theorem coeff_cmul (A B : ColumnMatrix) (i k : Fin 24) :
    coefficients ((cmul A B) k) i = combination (fun l => coefficients (A l) i) (B k) := by
  simpa only [coefficients_eq, cmul] using
    combination_mul (fun l => if i = l then (1 : ℤ) else 0) A (B k)

abbrev SameCoefficients (xs ys : Column) : Prop :=
  ∀ i : Fin 24, coefficients xs i = coefficients ys i

theorem combine_congr (v : Fin 24 → ℤ) {xs ys : Column} (h : SameCoefficients xs ys) :
    combination v xs = combination v ys := by
  simp only [combination_eq_sum, h]

theorem act_congr (A : ColumnMatrix) {xs ys : Column} (h : SameCoefficients xs ys) :
    SameCoefficients (act A xs) (act A ys) := by
  intro i
  simp only [coefficients_eq, combine_act]
  exact combine_congr _ h

theorem same_trans {xs ys zs : Column} (h : SameCoefficients xs ys)
    (h' : SameCoefficients ys zs) : SameCoefficients xs zs :=
  fun i => (h i).trans (h' i)

/- The sparse intermediate columns below retain their full 24 coefficients.
   Recording them at each factor prevents the raw list expansion from
   repeating terms that cancel. Each replacement is proved by the kernel. -/
def rInput : Fin 5 → Column :=
  ![[(0, 12), (1, 8)],
    [(0, -8), (2, 8)],
    [(0, 2), (3, 8)],
    [(0, 12), (1, 8)],
    [(0, -8), (2, 8)]]
def tOutput (j : Fin 5) (k : Fin 24) : ℤ :=
  let row0 : Fin 4 → ℤ := ![2, -1, 1, -1]
  let row1 : Fin 4 → ℤ := ![4, -2, 4, -5]
  if h : 20 ≤ k.val then
    (if outIndex j = 0 then row0 else row1) ⟨k.val - 20, by omega⟩
  else 0

def mid1 : Fin 5 → Column :=
  ![[(1, -16), (2, -16), (4, -16), (5, -16), (8, -8), (12, -16), (13, -8)],
    [(1, 8), (2, 8), (3, -8), (4, 8), (6, -8), (8, 8), (12, 8), (13, -8), (14, -16), (16, -8), (17, -8), (20, -8)],
    [(5, 8), (6, 8), (7, -8), (9, 8), (10, 8), (13, 8), (14, 8), (15, -8), (16, 8), (17, 16), (18, 8), (20, 8), (21, 8)],
    [(1, -16), (2, -16), (4, -16), (5, -16), (8, -8), (12, -16), (13, -8)],
    [(1, 8), (2, 8), (3, -8), (4, 8), (6, -8), (8, 8), (12, 8), (13, -8), (14, -16), (16, -8), (17, -8), (20, -8)]]
def mid2 : Fin 5 → Column :=
  ![[(0, -24), (1, -32), (2, -16), (4, -24), (5, -24), (8, -8), (12, -8), (13, -8), (16, 8)],
    [(0, 8), (1, -8), (2, -16), (5, -16), (6, -16), (12, -8), (13, -16), (14, -16), (16, -32), (17, -16), (20, -16)],
    [(1, 8), (3, -32), (4, 8), (5, 24), (6, 8), (7, -24), (8, 8), (9, 16), (10, 8), (12, 8), (13, 16), (14, 8), (15, -8), (16, 24), (17, 32), (18, 8), (20, 16), (21, 16)],
    [(0, -24), (1, -32), (2, -16), (4, -24), (5, -24), (8, -8), (12, -8), (13, -8), (16, 8)],
    [(0, 8), (1, -8), (2, -16), (5, -16), (6, -16), (12, -8), (13, -16), (14, -16), (16, -32), (17, -16), (20, -16)]]
def mid3 : Fin 5 → Column :=
  ![[(0, -40), (1, -48), (2, -24), (4, -48), (5, -48), (8, -24)],
    [(0, 24), (1, 8), (2, -16), (4, 8), (5, -16), (6, -16), (8, -16), (9, -16), (12, -32), (13, -48), (14, -32), (16, -48), (17, -32), (20, -32)],
    [(1, 24), (2, 40), (4, 24), (5, 88), (6, 80), (8, 40), (9, 80), (10, 40), (12, 24), (13, 48), (14, 32), (16, 48), (17, 80), (18, 32), (20, 32), (21, 32)],
    [(0, -40), (1, -48), (2, -24), (4, -48), (5, -48), (8, -24)],
    [(0, 24), (1, 8), (2, -16), (4, 8), (5, -16), (6, -16), (8, -16), (9, -16), (12, -32), (13, -48), (14, -32), (16, -48), (17, -32), (20, -32)]]
def mid4 : Fin 5 → Column :=
  ![[(0, -80), (1, -96), (2, -48), (4, -96), (5, -96), (8, -48)],
    [(0, 80), (1, 96), (2, 48), (4, 96), (5, 96), (8, 48)],
    [(0, -24), (1, -24), (4, -24), (6, 48), (9, 48), (10, 48)],
    [(0, -80), (1, -96), (2, -48), (4, -96), (5, -96), (8, -48)],
    [(0, 80), (1, 96), (2, 48), (4, 96), (5, 96), (8, 48)]]

set_option maxRecDepth 10000 in
theorem rInput_check (j : Fin 5) : SameCoefficients (rNumerator (inIndex j)) (rInput j) := by
  fin_cases j <;> decide +kernel

def tInner (i k : Fin 24) : ℤ :=
  if i = 0 then
    (![2, -3, 3, -1, 0, 2, -3, 1, -3, 2, 0, 0, 0, 1, -2, 1, 0, -1, 2, -1, 1, -1, 0, 0] :
      Fin 24 → ℤ) k
  else
    (![0, 0, 2, -1, 0, 1, -3, 1, -2, 3, -1, 1, 0, 1, -3, 2, 0, -1, 3, -2, 1, -2, 1, -1] :
      Fin 24 → ℤ) k

theorem outIndex_cases (j : Fin 5) : outIndex j = 0 ∨ outIndex j = 1 :=
  (by decide : ∀ i : Fin 5, outIndex i = 0 ∨ outIndex i = 1) j

set_option maxRecDepth 10000 in
theorem tInner_check (j : Fin 5) (k : Fin 24) :
    coefficients ((cadd cone tC) k) (outIndex j) = tInner (outIndex j) k := by
  rcases outIndex_cases j with h | h
  · rw [h]
    clear j h
    fin_cases k <;> decide +kernel
  · rw [h]
    clear j h
    fin_cases k <;> decide +kernel

theorem tOutput_check (j : Fin 5) (k : Fin 24) :
    coefficients (tNumerator k) (outIndex j) = tOutput j k := by
  simp only [tNumerator, coeff_cmul, tInner_check, tOutput]
  rcases outIndex_cases j with h | h
  · simp only [h]
    clear j h
    fin_cases k <;> decide +kernel
  · simp only [h]
    clear j h
    fin_cases k <;> decide +kernel

set_option maxRecDepth 10000 in
theorem mid1_check (j : Fin 5) : SameCoefficients
    (act sRight (act (zC 0) (rInput j))) (mid1 j) := by
  fin_cases j <;> decide +kernel

theorem mid2_check (j : Fin 5) : SameCoefficients (act sPrev (mid1 j)) (mid2 j) := by
  fin_cases j <;> decide +kernel

theorem mid3_check (j : Fin 5) : SameCoefficients (act sNext (mid2 j)) (mid3 j) := by
  fin_cases j <;> decide +kernel

theorem mid4_check (j : Fin 5) : SameCoefficients (act sLeft (mid3 j)) (mid4 j) := by
  fin_cases j <;> decide +kernel

theorem mid_check (j : Fin 5) :
    SameCoefficients (act sNumerator (act (zC 0) (rInput j))) (mid4 j) := by
  intro i
  simp only [coefficients_eq, sNumerator, combine_act_mul]
  have h2 := same_trans (act_congr sPrev (mid1_check j)) (mid2_check j)
  have h3 := same_trans (act_congr sNext h2) (mid3_check j)
  simpa only [coefficients_eq] using same_trans (act_congr sLeft h3) (mid4_check j) i

/- (14)–(15), with denominators 8·8 and 8·12·8 respectively. -/
set_option maxRecDepth 10000 in
theorem lNumerator_check (k : Fin 24) (j : Fin 5) :
    selected (lNumerator k) j =
      if (exponents k).1 = 1 ∧ (exponents k).2.1 = 2 then tableNumerator (exponents k).2.2 j else 0 := by
  simp only [selected, lNumerator, coeff_cmul, tOutput_check]
  rw [combine_congr _ (rInput_check j)]
  revert j
  fin_cases k <;> decide +kernel

set_option maxRecDepth 10000 in
theorem wNumerator_check (j : Fin 5) : selected wNumerator j = targetNumerator j := by
  simp only [selected, wNumerator, coeff_cmul, tOutput_check]
  rw [combine_congr _ (rInput_check j)]
  calc
    _ = combination (tOutput j) (act (zC 0) (act sNumerator (act (zC 0) (rInput j)))) := by
      simp only [combine_act]
    _ = combination (tOutput j) (act (zC 0) (mid4 j)) := by
      exact combine_congr _ (act_congr _ (mid_check j))
    _ = _ := by fin_cases j <;> decide +kernel

end


end
end CompatSparseCertificate
/- END SparseCertificate.lean -/

/- BEGIN compatibility source helpers/CyclicCommutantSpanning.lean; SHA256 3b4596cc43eba43b0ae9673b7af661ff61bf68532d388f2641fabfba5c2b025a -/
/- Compatibility extraction of the checked native CyclicCommutantSpanning.
   The theorem type and proof body are byte-identical to the native module.
   Only the Complex import path and numeric option scope are adapted for the official
   Lean 4.33.1 / Mathlib 0df444a compatibility package.
   This module grants no native workflow proof credit. -/

set_option maxHeartbeats 2000000 in
theorem CyclicCommutantSpanning : (
∀ {V : Type*} [AddCommGroup V] [Module Complex V]
    (v : Module.Basis (Fin 2 × Fin 3 × Fin 4) Complex V)
    (Z : Fin 4 → Module.End Complex V),
  (∀ i j, Commute (Z i) (Z j)) →
  let M : Fin 2 × Fin 3 × Fin 4 → Module.End Complex V := fun a =>
    Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val
  (∀ a, M a (v (0, 0, 0)) = v a) →
  ∀ P ∈ Algebra.adjoin Complex (Set.range Z),
    ∃ c : Fin 2 × Fin 3 × Fin 4 → Complex,
      P = Finset.sum Finset.univ (fun a => c a • M a)
) :=
(by
  intro V _ _ v Z hZ
  dsimp only
  intro hcyclic P hP
  let M : Fin 2 × Fin 3 × Fin 4 → Module.End Complex V := fun a =>
    Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val
  change ∀ a, M a (v (0, 0, 0)) = v a at hcyclic
  change ∃ c : Fin 2 × Fin 3 × Fin 4 → Complex,
    P = Finset.sum Finset.univ (fun a => c a • M a)
  have hMZ (a) (i) : Commute (M a) (Z i) := by
    dsimp only [M]
    exact (((hZ 1 i).pow_left _).mul_left ((hZ 2 i).pow_left _)).mul_left
      ((hZ 3 i).pow_left _)
  -- The reviewed endpoint expresses polynomial operators by the generated
  -- subalgebra. Adjoin induction extends generator commutation to every P.
  have hMP (a) : Commute (M a) P :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hP (by
      rintro _ ⟨i, rfl⟩
      exact hMZ a i)
  have hMM (a b) : Commute (M a) (M b) := by
    dsimp only [M]
    exact (((hMZ a 1).pow_right _).mul_right ((hMZ a 2).pow_right _)).mul_right
      ((hMZ a 3).pow_right _)
  -- Lemma 3 expands P v₀ and uses the cyclic hypothesis on each basis vector.
  let c : Fin 2 × Fin 3 × Fin 4 → Complex := fun a => v.repr (P (v (0, 0, 0))) a
  have hcoeff : Finset.sum Finset.univ (fun a => c a • v a) = P (v (0, 0, 0)) :=
    v.sum_repr _
  refine ⟨c, v.ext ?_⟩
  intro b
  have hPb : P (v b) = M b (P (v (0, 0, 0))) := by
    rw [← hcyclic b]
    exact DFunLike.congr_fun (hMP b).eq.symm _
  have hMb (a) : M b (v a) = M a (v b) := by
    rw [← hcyclic a, ← hcyclic b]
    exact DFunLike.congr_fun (hMM b a).eq _
  calc
    P (v b) = M b (P (v (0, 0, 0))) := hPb
    _ = M b (Finset.sum Finset.univ (fun a => c a • v a)) :=
      congrArg (M b) hcoeff.symm
    _ = Finset.sum Finset.univ (fun a => c a • M a (v b)) := by
      simp only [map_sum, map_smul, hMb]
    _ = (Finset.sum Finset.univ (fun a => c a • M a)) (v b) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply])
/- END helpers/CyclicCommutantSpanning.lean -/

/- BEGIN compatibility source MatrixObstruction.lean; SHA256 3c40451969e9887aa95d4320ab81e5c9934cdb96a83f762970d572bfd0678b55 -/
namespace CompatMatrixObstruction
noncomputable section
open scoped BigOperators
open CompatFiniteModel CompatSparseCertificate

abbrev V := Fin 24 → Complex
abbrev basis : Module.Basis (Fin 24) Complex V := Pi.basisFun Complex (Fin 24)
abbrev E := Module.End Complex V

def transfer : Matrix (Fin 24) (Fin 24) ℤ →+* E :=
  (Matrix.toLinAlgEquiv basis).toRingHom.comp ((Int.castRingHom Complex).mapMatrix)

def realize (a : ColumnMatrix) : E := transfer (matrix a)

theorem realize_mul (a b : ColumnMatrix) :
    realize (CompatSparseCertificate.cmul a b) = realize a * realize b := by
  rw [realize, CompatSparseCertificate.matrix_mul, map_mul]
  rfl

theorem realize_add (a b : ColumnMatrix) :
    realize (CompatSparseCertificate.cadd a b) = realize a + realize b := by
  rw [realize, CompatSparseCertificate.matrix_add, map_add]
  rfl

theorem realize_sub (a b : ColumnMatrix) :
    realize (CompatSparseCertificate.csub a b) = realize a - realize b := by
  rw [realize, CompatSparseCertificate.matrix_sub, map_sub]
  rfl

theorem realize_one : realize CompatSparseCertificate.cone = 1 := by
  rw [realize, CompatSparseCertificate.matrix_one, map_one]

theorem realize_pow (a : ColumnMatrix) (n : ℕ) :
    realize (CompatSparseCertificate.cpow a n) = realize a ^ n := by
  rw [realize, CompatSparseCertificate.matrix_pow, map_pow]
  rfl

def Z (i : Fin 4) : E := transfer (dotMatrix i)
def S (i : Fin 3) : E := transfer (reflectionMatrix i)
def M (k : Fin 24) : E := artin (Z 1) (Z 2) (Z 3) k

def tOp : E := (8 : Complex)⁻¹ • realize tNumerator
def sOp : E := (12 : Complex)⁻¹ • realize sNumerator
def rOp : E := (8 : Complex)⁻¹ • realize rNumerator
def L (k : Fin 24) : E := tOp * M k * rOp
def targetOp : E := tOp * (-Z 0) * sOp * (-Z 0) * rOp

theorem realizeM (k : Fin 24) : realize (mC k) = M k := by
  simp only [mC, M, artin, realize_mul, realize_pow]
  rfl

theorem realizeL (k : Fin 24) : L k = (64 : Complex)⁻¹ • realize (lNumerator k) := by
  unfold L tOp rOp
  rw [← realizeM]
  simp only [lNumerator, realize_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show (8 : Complex)⁻¹ * 8⁻¹ = 64⁻¹ by norm_num]

theorem realizeW : targetOp = (768 : Complex)⁻¹ • realize wNumerator := by
  unfold targetOp tOp sOp rOp
  change ((8 : Complex)⁻¹ • realize tNumerator) * (-realize (dotColumn 0)) *
    ((12 : Complex)⁻¹ • realize sNumerator) * (-realize (dotColumn 0)) *
    ((8 : Complex)⁻¹ • realize rNumerator) = _
  simp only [wNumerator, realize_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show (8 : Complex)⁻¹ * (12⁻¹ * 8⁻¹) = 768⁻¹ by norm_num]
  apply congrArg (fun f : E => (768 : Complex)⁻¹ • f)
  have cancelSigns (a b c d : E) : a * (-b) * c * (-b) * d = a * b * c * b * d := by
    rw [mul_neg a b, neg_mul (a * b) c, neg_mul_neg]
  exact cancelSigns _ _ _ _

def entry (j : Fin 5) : E →ₗ[Complex] Complex :=
  (basis.coord (outIndex j)).comp (LinearMap.applyₗ (R := Complex) (basis (inIndex j)))
def v : E →ₗ[Complex] (Fin 5 → Complex) := LinearMap.pi entry
def weights : Fin 5 → Complex := ![-169, -209, -2, 32, 39]
def ell : E →ₗ[Complex] Complex := ∑ j, weights j • entry j

theorem entry_realize (a : ColumnMatrix) (j : Fin 5) :
    entry j (realize a) = (selected a j : Complex) := by
  change basis.repr ((Matrix.toLinAlgEquiv basis ((Int.castRingHom Complex).mapMatrix (matrix a)))
    (basis (inIndex j))) (outIndex j) = _
  rw [← LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_toLinAlgEquiv]
  rfl
def table : Fin 4 → Fin 5 → Complex :=
  ![![1/4, -1/8, -1/16, 1/2, 0], ![-1/16, 0, -1/32, 1/8, -3/8],
    ![1/16, -1/8, 1/32, 1/8, -1/2], ![-3/16, 1/8, -1/32, -15/16, 5/8]]
def targetEntries : Fin 5 → Complex := ![1/8, -1/8, 0, 1/4, -1/4]

theorem normalize_table (c : Fin 4) (j : Fin 5) :
    (64 : Complex)⁻¹ * (tableNumerator c j : Complex) = table c j := by
  fin_cases c <;> fin_cases j <;> norm_num [tableNumerator, table]

theorem normalize_target (j : Fin 5) :
    (768 : Complex)⁻¹ * (targetNumerator j : Complex) = targetEntries j := by
  fin_cases j <;> norm_num [targetNumerator, targetEntries]

theorem v_L (k : Fin 24) :
    v (L k) = if (exponents k).1 = 1 ∧ (exponents k).2.1 = 2 then table (exponents k).2.2 else 0 := by
  funext j
  change entry j (L k) = _
  rw [realizeL, map_smul, entry_realize, lNumerator_check]
  split_ifs <;> simp [normalize_table]

theorem v_target : v targetOp = targetEntries := by
  funext j
  change entry j targetOp = _
  rw [realizeW, map_smul, entry_realize, wNumerator_check]
  exact normalize_target j

theorem ell_read (U : E) : ell U = ∑ j, weights j * v U j := by
  simp only [ell, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem ell_table (c : Fin 4) : ∑ j, weights j * table c j = 0 := by
  fin_cases c <;> norm_num [Fin.sum_univ_succ, table, weights]

theorem ell_L (k : Fin 24) : ell (L k) = 0 := by
  rw [ell_read, v_L]
  split_ifs with h
  · exact ell_table _
  · simp

theorem ell_target : ell targetOp = 13/4 := by
  rw [ell_read, v_target]
  norm_num [Fin.sum_univ_succ, weights, targetEntries]


theorem M_as_transfer (k : Fin 24) :
    M k = transfer (matrix (CompatFiniteModel.monomialColumns k)) := by
  simp only [M, artin, CompatFiniteModel.monomialColumns,
    CompatFiniteModel.matrix_mul, CompatFiniteModel.matrix_pow, map_mul, map_pow]
  rfl

theorem cyclicM (k : Fin 24) : M k (basis 0) = basis k := by
  rw [M_as_transfer]
  apply basis.repr.injective
  ext i
  change basis.repr ((Matrix.toLinAlgEquiv basis
    ((Int.castRingHom Complex).mapMatrix (matrix (CompatFiniteModel.monomialColumns k))))
      (basis 0)) i = (basis.repr (basis k)) i
  rw [← LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_toLinAlgEquiv]
  change ((matrix (CompatFiniteModel.monomialColumns k) i 0 : ℤ) : Complex) = _
  rw [CompatFiniteModel.cyclic_check]
  simp [Pi.single_apply, eq_comm]

theorem hZ (i j : Fin 4) : Commute (Z i) (Z j) :=
  (show Commute (dotMatrix i) (dotMatrix j) from CompatFiniteModel.dot_commute_check i j).map transfer

theorem indexedSpan (P : E) (hP : P ∈ Algebra.adjoin Complex (Set.range Z)) :
    ∃ c : (Fin 2 × Fin 3 × Fin 4) → Complex,
      P = ∑ a, c a • M (exponents.symm a) := by
  have hM (a : Fin 2 × Fin 3 × Fin 4) :
      Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val = M (exponents.symm a) := by
    simp only [M, artin, Equiv.apply_symm_apply]
  have hcyclic (a : Fin 2 × Fin 3 × Fin 4) :
      (Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val)
          ((basis.reindex exponents) (0, 0, 0)) = (basis.reindex exponents) a := by
    rw [hM, Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    rw [show exponents.symm (0, 0, 0) = 0 by decide]
    exact cyclicM _
  obtain ⟨c, hc⟩ := CyclicCommutantSpanning (basis.reindex exponents) Z hZ hcyclic P hP
  exact ⟨c, by simpa only [hM] using hc⟩

theorem ell_polynomial (P : E) (hP : P ∈ Algebra.adjoin Complex (Set.range Z)) :
    ell (tOp * P * rOp) = 0 := by
  obtain ⟨c, hc⟩ := indexedSpan P hP
  let f : E →ₗ[Complex] Complex :=
    ell.comp ((LinearMap.mulRight Complex rOp).comp (LinearMap.mulLeft Complex tOp))
  change f P = _
  rw [hc, map_sum]
  exact Finset.sum_eq_zero fun a _ => by
    rw [map_smul]
    change c a • ell (L (exponents.symm a)) = _
    rw [ell_L, smul_zero]

theorem separates (P : E) (hP : P ∈ Algebra.adjoin Complex (Set.range Z)) :
    targetOp ≠ tOp * P * rOp := by
  intro h
  have h' := congrArg ell h
  rw [ell_target, ell_polynomial P hP] at h'
  norm_num at h'

end
end CompatMatrixObstruction
/- END MatrixObstruction.lean -/

/- BEGIN compatibility source TableauData.lean; SHA256 6b5a7ef2cc328e06dcd10fb4c3d552173e2353f1fe0b5c054d7196953900b67d -/
/- Fixed tableaux and exact Young-subgroup/cover calculations adapted from
 the verified native RowColumnSeparatingCertificate, without native suppliers. -/
namespace CompatTableaux
noncomputable section
open OMA.S_mo_469530
open scoped BigOperators
abbrev W := OMA.S_mo_469530.W 4

def parabolicPerms : Finset W := Finset.univ.filter (fun w : W => w 3 = 3)
abbrev Shape := { μ : YoungDiagram // YoungDiagram.card μ = 4 }
abbrev Cells (shape : Shape) := { c : Nat × Nat // c ∈ shape.1.cells }

def shapeT : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), by decide⟩
def shapeS : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), by decide⟩
def shapeR : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), by decide⟩

abbrev cellsT : Fin 4 → Nat × Nat := ![(0, 0), (1, 0), (2, 0), (0, 1)]
abbrev cellsS : Fin 4 → Nat × Nat := ![(0, 0), (0, 1), (1, 0), (1, 1)]
abbrev cellsR : Fin 4 → Nat × Nat := ![(0, 0), (0, 1), (0, 2), (1, 0)]

def cell (shape : Shape) (U : Tableau 4 shape) (i : Fin 4) :
    Nat × Nat := (U.symm i).val

def tableau (shape : Shape) (c : Fin 4 → Nat × Nat)
    (hc : ∀ i, c i ∈ shape.1.cells) (hi : Function.Injective c) :
    Tableau 4 shape :=
  (Equiv.ofBijective (fun i => (⟨c i, hc i⟩ : Cells shape))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hi (congrArg Subtype.val h),
        by rw [Fintype.card_fin, Fintype.card_coe]; exact shape.2.symm⟩)).symm

def T : Tableau 4 shapeT :=
  tableau shapeT cellsT (by decide) (by decide)
def S : Tableau 4 shapeS :=
  tableau shapeS cellsS (by decide) (by decide)
def R : Tableau 4 shapeR :=
  tableau shapeR cellsR (by decide) (by decide)

theorem standard_of_cells (shape : Shape) (U : Tableau 4 shape)
    (c : Fin 4 → Nat × Nat) (hc : cell shape U = c)
    (hrow : ∀ a b, (c b).1 = (c a).1 → (c b).2 = (c a).2 + 1 → a < b)
    (hcol : ∀ a b, (c b).1 = (c a).1 + 1 → (c b).2 = (c a).2 → a < b) :
    IsStandard 4 shape U := by
  let e : Cells shape ≃ Fin 4 := U
  have readCell (p : Cells shape) : c (e p) = p.val := by
    rw [← hc]
    exact congrArg Subtype.val (e.symm_apply_apply p)
  constructor
  · intro i j h h'
    change e ⟨(i, j), h⟩ < e ⟨(i, j + 1), h'⟩
    apply hrow
    · rw [readCell, readCell]
    · rw [readCell, readCell]
  · intro i j h h'
    change e ⟨(i, j), h⟩ < e ⟨(i + 1, j), h'⟩
    apply hcol
    · rw [readCell, readCell]
    · rw [readCell, readCell]

theorem standard_T : IsStandard 4 shapeT T :=
  standard_of_cells shapeT T cellsT rfl (by decide) (by decide)
theorem standard_S : IsStandard 4 shapeS S :=
  standard_of_cells shapeS S cellsS rfl (by decide) (by decide)
theorem standard_R : IsStandard 4 shapeR R :=
  standard_of_cells shapeR R cellsR rfl (by decide) (by decide)

def hookProduct (shape : Shape) : Nat :=
  ∏ c ∈ shape.1.cells, ((shape.1.rowLen c.1 - c.2) +
    (shape.1.colLen c.2 - c.1) - 1)

theorem hooks_T : hookProduct shapeT = 8 := by
  simp only [hookProduct, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide
theorem hooks_S : hookProduct shapeS = 12 := by
  simp only [hookProduct, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide
theorem hooks_R : hookProduct shapeR = 8 := by
  simp only [hookProduct, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide

def rowPerms (shape : Shape) (U : Tableau 4 shape) : Finset W :=
  @Finset.filter W (fun w => ∀ i, (cell shape U (w i)).1 = (cell shape U i).1)
    (Classical.decPred _) Finset.univ

def colPerms (shape : Shape) (U : Tableau 4 shape) : Finset W :=
  @Finset.filter W (fun w => ∀ i, (cell shape U (w i)).2 = (cell shape U i).2)
    (Classical.decPred _) Finset.univ

theorem mem_rowPerms (shape : Shape) (U : Tableau 4 shape) (w : W) :
    w ∈ rowPerms shape U ↔ ∀ i, (cell shape U (w i)).1 = (cell shape U i).1 := by
  simp only [rowPerms, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_colPerms (shape : Shape) (U : Tableau 4 shape) (w : W) :
    w ∈ colPerms shape U ↔ ∀ i, (cell shape U (w i)).2 = (cell shape U i).2 := by
  simp only [colPerms, Finset.mem_filter, Finset.mem_univ, true_and]

abbrev t : W := Equiv.swap 0 3
abbrev r01 : W := Equiv.swap 0 1
abbrev r23 : W := Equiv.swap 2 3
abbrev c02 : W := Equiv.swap 0 2
abbrev c13 : W := Equiv.swap 1 3

def quad (u v : W) : Finset W := {1, u, v, u * v}

theorem rows_T : rowPerms shapeT T = {1, t} := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsT (w i)).1 = (cellsT i).1) ↔ w ∈ ({1, t} : Finset W)
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsT (w i)).1 = (cellsT i).1) ↔
    w ∈ ({1, t} : Finset W)) w

theorem cols_T : colPerms shapeT T = parabolicPerms := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsT (w i)).2 = (cellsT i).2) ↔ w ∈ parabolicPerms
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsT (w i)).2 = (cellsT i).2) ↔
    w ∈ parabolicPerms) w

theorem rows_R : rowPerms shapeR R = parabolicPerms := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsR (w i)).1 = (cellsR i).1) ↔ w ∈ parabolicPerms
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsR (w i)).1 = (cellsR i).1) ↔
    w ∈ parabolicPerms) w

theorem cols_R : colPerms shapeR R = {1, t} := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsR (w i)).2 = (cellsR i).2) ↔ w ∈ ({1, t} : Finset W)
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsR (w i)).2 = (cellsR i).2) ↔
    w ∈ ({1, t} : Finset W)) w

theorem rows_S : rowPerms shapeS S = quad r01 r23 := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsS (w i)).1 = (cellsS i).1) ↔ w ∈ quad r01 r23
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsS (w i)).1 = (cellsS i).1) ↔
    w ∈ quad r01 r23) w

theorem cols_S : colPerms shapeS S = quad c02 c13 := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsS (w i)).2 = (cellsS i).2) ↔ w ∈ quad c02 c13
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsS (w i)).2 = (cellsS i).2) ↔
    w ∈ quad c02 c13) w

theorem sum_quad {M : Type*} [AddCommMonoid M] (f : W → M) (u v : W)
    (h₁ : 1 ∉ ({u, v, u * v} : Finset W))
    (hu : u ∉ ({v, u * v} : Finset W)) (hv : v ≠ u * v) :
    ∑ w ∈ quad u v, f w = f 1 + f u + f v + f (u * v) := by
  rw [quad, Finset.sum_insert h₁, Finset.sum_insert hu, Finset.sum_pair hv]
  simp only [add_assoc]

def shapeBottom : Shape := ⟨YoungDiagram.ofRowLens [1, 1, 1, 1] (by decide), by decide⟩
def shapeTop : Shape := ⟨YoungDiagram.ofRowLens [4] (by decide), by decide⟩

theorem classifyLists (l : List ℕ) (hs : l.SortedGE)
    (hp : ∀ x ∈ l, 0 < x) (ht : l.sum = 4) :
    l = [1, 1, 1, 1] ∨ l = [2, 1, 1] ∨ l = [2, 2] ∨ l = [3, 1] ∨ l = [4] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  · simp at ht
  · simp_all
  · have hp' : 0 < a ∧ 0 < b := ⟨hp a (by simp), hp b (by simp)⟩
    have hab : b ≤ a := (List.pairwise_cons.mp hs.pairwise).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, List.cons.injEq, List.cons_ne_nil,
      and_false, and_true, or_false, add_zero] at ht ⊢
    omega
  · have hp' : 0 < a ∧ 0 < b ∧ 0 < c := ⟨hp a (by simp), hp b (by simp), hp c (by simp)⟩
    have hab : b ≤ a := (List.pairwise_cons.mp hs.pairwise).1 b (by simp)
    have hbc : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hs.pairwise).2).1 c (by simp)
    simp only [List.sum_cons, List.sum_nil, List.cons.injEq, List.cons_ne_nil,
      and_false, and_true, or_false, add_zero] at ht ⊢
    omega
  · have hp' : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d :=
      ⟨hp a (by simp), hp b (by simp), hp c (by simp), hp d (by simp)⟩
    simp only [List.sum_cons, List.sum_nil, List.cons.injEq, List.cons_ne_nil,
      and_false, and_true, or_false, add_zero] at ht ⊢
    omega
  · have hp' : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e :=
      ⟨hp a (by simp), hp b (by simp), hp c (by simp), hp d (by simp), hp e (by simp)⟩
    simp only [List.sum_cons] at ht
    omega

/- Local compatibility backport of the later Mathlib YoungDiagram lemma;
   same elementary fiber-cardinality proof, no new assumption. -/
theorem sum_rowLens_eq_card (μ : YoungDiagram) : μ.rowLens.sum = μ.card := by
  have hf : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) := by
    intro c hc
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem (le_refl _) (Nat.zero_le _) hc
  have hr : ∀ i ∈ Finset.range (μ.colLen 0), ({c ∈ μ.cells | c.1 = i}).card = μ.rowLen i := by
    intro i _hi
    rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hf, Finset.sum_congr rfl hr,
    YoungDiagram.rowLens, Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range,
    Multiset.map_coe, Multiset.sum_coe]

theorem classifyShapes (d : Shape) :
    d = shapeBottom ∨ d = shapeT ∨ d = shapeS ∨ d = shapeR ∨ d = shapeTop := by
  have hs := classifyLists d.val.rowLens d.val.rowLens_sorted d.val.pos_of_mem_rowLens
    ((sum_rowLens_eq_card d.val).trans d.property)
  have attach {w : List ℕ} (h : d.val.rowLens = w) (hw : w.SortedGE) :
      d.val = YoungDiagram.ofRowLens w hw := by
    conv_lhs => rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := d.val)]
    congr
  rcases hs with h | h | h | h | h
  · exact Or.inl (Subtype.ext (attach h (by decide)))
  · exact Or.inr (Or.inl (Subtype.ext (attach h (by decide))))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (attach h (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (attach h (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (attach h (by decide))))))

def rowPrefix (d : Shape) (k : Nat) := ∑ i ∈ Finset.range k, d.val.rowLen i
def strictDom (d e : Shape) := d ≠ e ∧ ∀ k, rowPrefix d k ≤ rowPrefix e k
def cover (d e : Shape) := strictDom d e ∧ ¬ ∃ f, strictDom d f ∧ strictDom f e

/- The five decreasing positive row lists exhaust size four. The registered
   dominance endpoint gives the common rowPrefix total after the last row. -/
theorem prefix_full (d : Shape) (k : Nat) (hk : d.val.rowLens.length ≤ k) :
    rowPrefix d k = 4 := by
  have row_index_lt (c : Nat × Nat) (hc : c ∈ d.val.cells) :
      c.1 < d.val.rowLens.length := by
    rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
    exact YoungDiagram.up_left_mem d.val (Nat.le_refl _) (Nat.zero_le _) hc
  have hrows : ∀ c ∈ d.val.cells, c.1 ∈ Finset.range k :=
    fun c hc => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (row_index_lt c hc) hk)
  have total := Finset.card_eq_sum_card_fiberwise hrows
  change d.val.cells.card =
    Finset.sum (Finset.range k) (fun i => (YoungDiagram.row d.val i).card) at total
  simp only [← YoungDiagram.rowLen_eq_card] at total
  exact total.symm.trans d.property

theorem shortDom (d e : Shape) (hd : d.val.rowLens.length ≤ 4)
    (he : e.val.rowLens.length ≤ 4) (hne : d ≠ e)
    (h : ∀ k : Fin 4, rowPrefix d k.val ≤ rowPrefix e k.val) : strictDom d e := by
  refine ⟨hne, fun k => ?_⟩
  by_cases hk : k < 4
  · exact h ⟨k, hk⟩
  · rw [prefix_full d k (hd.trans (Nat.le_of_not_gt hk)),
      prefix_full e k (he.trans (Nat.le_of_not_gt hk))]

theorem length_shape {w : List ℕ} (hw : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w hw).rowLens.length = w.length :=
  YoungDiagram.rowLens_length_ofRowLens hp

theorem coverTS : cover shapeT shapeS := by
  have hlenT : shapeT.val.rowLens.length ≤ 4 := by
    change (YoungDiagram.ofRowLens [2, 1, 1] (by decide)).rowLens.length ≤ 4
    rw [length_shape _ (by simp)]
    decide
  have hlenS : shapeS.val.rowLens.length ≤ 4 := by
    change (YoungDiagram.ofRowLens [2, 2] (by decide)).rowLens.length ≤ 4
    rw [length_shape _ (by simp)]
    decide
  refine ⟨shortDom _ _ hlenT hlenS (by
    intro h
    have e := congrArg (fun d => rowPrefix d 2) h
    exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, shapeS]; decide : rowPrefix shapeT 2 ≠ rowPrefix shapeS 2) e) (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, shapeS]; decide), ?_⟩
  rintro ⟨f, hTf, hfS⟩
  rcases classifyShapes f with rfl | rfl | rfl | rfl | rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT]; decide : ¬ rowPrefix shapeT 1 ≤ rowPrefix shapeBottom 1) (hTf.2 1)
  · exact hTf.1 rfl
  · exact hfS.1 rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeR]; decide : ¬ rowPrefix shapeR 1 ≤ rowPrefix shapeS 1) (hfS.2 1)
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeTop]; decide : ¬ rowPrefix shapeTop 1 ≤ rowPrefix shapeS 1) (hfS.2 1)

theorem coverSR : cover shapeS shapeR := by
  have hlenS : shapeS.val.rowLens.length ≤ 4 := by
    change (YoungDiagram.ofRowLens [2, 2] (by decide)).rowLens.length ≤ 4
    rw [length_shape _ (by simp)]
    decide
  have hlenR : shapeR.val.rowLens.length ≤ 4 := by
    change (YoungDiagram.ofRowLens [3, 1] (by decide)).rowLens.length ≤ 4
    rw [length_shape _ (by simp)]
    decide
  refine ⟨shortDom _ _ hlenS hlenR (by
    intro h
    have e := congrArg (fun d => rowPrefix d 1) h
    exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeR]; decide : rowPrefix shapeS 1 ≠ rowPrefix shapeR 1) e) (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeR]; decide), ?_⟩
  rintro ⟨f, hSf, hfR⟩
  rcases classifyShapes f with rfl | rfl | rfl | rfl | rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeS]; decide : ¬ rowPrefix shapeS 1 ≤ rowPrefix shapeBottom 1) (hSf.2 1)
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, shapeS]; decide : ¬ rowPrefix shapeS 2 ≤ rowPrefix shapeT 2) (hSf.2 2)
  · exact hSf.1 rfl
  · exact hfR.1 rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeR, shapeTop]; decide : ¬ rowPrefix shapeTop 1 ≤ rowPrefix shapeR 1) (hfR.2 1)


theorem strictPrefix_iff (d e : Shape) : OMA.S_mo_469530.strict d e ↔ strictDom d e := by
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨hne.symm, fun k => ?_⟩
    let stop := max d.val.rowLens.length e.val.rowLens.length
    by_cases hk : k ≤ stop
    · exact h ⟨k, Nat.lt_succ_of_le hk⟩
    · have hs : stop ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hk)
      rw [prefix_full d k ((Nat.le_max_left _ _).trans hs),
        prefix_full e k ((Nat.le_max_right _ _).trans hs)]
  · rintro ⟨hne, h⟩
    exact ⟨fun k => h k.val, hne.symm⟩

theorem official_cover (d e : Shape) (h : cover d e) : OMA.S_mo_469530.cover 4 d e := by
  refine ⟨(strictPrefix_iff d e).mpr h.1, ?_⟩
  rintro ⟨f, hdf, hfe⟩
  exact h.2 ⟨f, (strictPrefix_iff d f).mp hdf, (strictPrefix_iff f e).mp hfe⟩

abbrev stdT : Std 4 shapeT := ⟨T, standard_T⟩
abbrev stdS : Std 4 shapeS := ⟨S, standard_S⟩
abbrev stdR : Std 4 shapeR := ⟨R, standard_R⟩

end
end CompatTableaux
/- END TableauData.lean -/

/- BEGIN compatibility source QuotientModel.lean; SHA256 26f16ad2bb4b5b852500fa0a61c8dcdc3275fe6e444a32869bc736522e8d7072 -/
namespace CompatQuotientModel
noncomputable section
open OMA.S_mo_469530 CompatFiniteModel CompatMatrixObstruction

abbrev transfer := CompatMatrixObstruction.transfer

def assign : Generators 4 → CompatMatrixObstruction.E :=
  Sum.elim (fun j => transfer (-dotMatrix j)) (fun i => transfer (reflectionMatrix i))

def freeModel : Free 4 →ₐ[Complex] CompatMatrixObstruction.E := FreeAlgebra.lift Complex assign

theorem freeModel_dot (j : Fin 4) : freeModel (freeDot j) = transfer (-dotMatrix j) :=
  FreeAlgebra.lift_ι_apply assign (Sum.inl j)

theorem freeModel_reflection (i : Fin 3) :
    freeModel (freeReflection i) = transfer (reflectionMatrix i) :=
  FreeAlgebra.lift_ι_apply assign (Sum.inr i)

theorem source_lo (i : Fin 3) : OMA.S_mo_469530.lo (n := 4) i = CompatFiniteModel.lo i := by
  apply Fin.ext
  rfl

theorem source_hi (i : Fin 3) : OMA.S_mo_469530.hi (n := 4) i = CompatFiniteModel.hi i := by
  apply Fin.ext
  rfl

theorem freeModel_relator (r : Free 4) (h : r ∈ relators 4) : freeModel r = 0 := by
  rcases h with ⟨i, j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
    ⟨i, j, hlo, hhi, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  all_goals
    simp only [map_sub, map_mul, map_pow, map_one, freeModel_dot, freeModel_reflection, sub_eq_zero]
  · have h : (-dotMatrix i) * (-dotMatrix j) = (-dotMatrix j) * (-dotMatrix i) := by
      simpa only [neg_mul_neg] using dot_commute_check i j
    simpa only [map_mul] using congrArg transfer h
  · simpa only [map_pow, map_one] using congrArg transfer (reflection_square_check i)
  · simpa only [map_mul] using congrArg transfer (reflection_braid_check i j hij)
  · simpa only [map_mul] using congrArg transfer (reflection_far_check i j hij)
  · simpa only [map_mul] using congrArg transfer (far_mixed_check i j hlo hhi)
  · simpa only [map_mul, map_sub, map_one, source_hi, source_lo] using congrArg transfer (hi_mixed_check i)
  · simpa only [map_mul, map_sub, map_one, source_hi, source_lo] using congrArg transfer (lo_mixed_check i)

theorem freeModel_factors : (ideal 4).ringCon ≤ RingCon.ker freeModel.toRingHom := by
  have h : ideal 4 ≤ TwoSidedIdeal.ker freeModel.toRingHom :=
    TwoSidedIdeal.span_le.mpr (fun r hr =>
      (TwoSidedIdeal.mem_ker freeModel.toRingHom).mpr (freeModel_relator r hr))
  intro a b hab
  have hab' := h ((TwoSidedIdeal.rel_iff (ideal 4) a b).mp hab)
  apply (RingCon.ker_apply _).mpr
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (TwoSidedIdeal.mem_ker _).mp hab'

def representation : H 4 →ₐ[Complex] CompatMatrixObstruction.E :=
  RingCon.liftₐ (ideal 4).ringCon freeModel freeModel_factors

theorem representation_x (j : Fin 4) :
    representation (x 4 j) = - CompatMatrixObstruction.Z j := by
  change freeModel (freeDot j) = _
  rw [freeModel_dot, map_neg]
  rfl

theorem representation_s (i : Fin 3) :
    representation (s 4 i) = CompatMatrixObstruction.S i := by
  change freeModel (freeReflection i) = _
  rw [freeModel_reflection]
  rfl

theorem polynomial_mem (dot : Pol 4 →ₐ[Complex] H 4)
    (hDot : ∀ j, dot (MvPolynomial.X j) = x 4 j) (F : Pol 4) :
    representation (dot F) ∈ Algebra.adjoin Complex (Set.range CompatMatrixObstruction.Z) := by
  let D := Algebra.adjoin Complex (Set.range CompatMatrixObstruction.Z)
  change representation (dot F) ∈ D
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact D.algebraMap_mem c
  | add F G hF hG =>
    rw [map_add, map_add]
    exact D.add_mem hF hG
  | mul_X F j hF =>
    rw [map_mul, map_mul, hDot, representation_x]
    exact D.mul_mem hF (D.neg_mem (Algebra.subset_adjoin (Set.mem_range_self j)))

end
end CompatQuotientModel
/- END QuotientModel.lean -/

/- BEGIN compatibility source YoungImages.lean; SHA256 493b898218c3ae38700a8df776018df465d7f6a4b7d6312a7d864413f52a8e21 -/
namespace CompatYoungImages
noncomputable section
open scoped BigOperators
open OMA.S_mo_469530 CompatTableaux CompatFiniteModel CompatMatrixObstruction

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev E := CompatMatrixObstruction.E
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev W := OMA.S_mo_469530.W 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def permSign (w : W) : Complex := ((Equiv.Perm.sign w : Int) : Complex)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def A (g : W →* E) : E := ∑ w ∈ parabolicPerms, permSign w • g w
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def B (g : W →* E) : E := ∑ w ∈ parabolicPerms, g w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def rc (g : W →* E) (shape : CompatTableaux.Shape) (U : Tableau 4 shape) : E :=
  ((hookProduct shape : Complex)⁻¹) •
    ((∑ w ∈ rowPerms shape U, g w) * (∑ w ∈ colPerms shape U, permSign w • g w))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem negative_scalar (f : E) : (-1 : Complex) • f = -f := by
  apply LinearMap.ext
  intro u
  funext k
  change (-1 : Complex) * f u k = -(f u k)
  exact neg_one_mul _

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem permSign_one : permSign 1 = 1 := by simp [permSign]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem permSign_swap {i j : Fin 4} (h : i ≠ j) : permSign (Equiv.swap i j) = -1 := by
  simp [permSign, Equiv.Perm.sign_swap h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem permSign_mul (u v : W) : permSign (u * v) = permSign u * permSign v := by
  simp [permSign, Equiv.Perm.sign_mul]

-- Manuscript §2, Theorem 1, step 1, equation (7).
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rc_T (g : W →* E) : rc g shapeT T = ((8 : Complex)⁻¹) • ((1 + g t) * A g) := by
  rw [rc, hooks_T, rows_T, cols_T, A, Finset.sum_pair (by decide : (1 : W) ≠ t), map_one]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rc_R (g : W →* E) : rc g shapeR R = ((8 : Complex)⁻¹) • (B g * (1 - g t)) := by
  rw [rc, hooks_R, rows_R, cols_R, B, Finset.sum_pair (by decide : (1 : W) ≠ t),
    permSign_one, permSign_swap (by decide : (0 : Fin 4) ≠ 3), map_one, one_smul, negative_scalar,
    sub_eq_add_neg]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rc_S (g : W →* E) : rc g shapeS CompatTableaux.S = ((12 : Complex)⁻¹) •
    ((1 + g r01) * (1 + g r23) * (1 - g c02) * (1 - g c13)) := by
  have rows : ∑ w ∈ quad r01 r23, g w = (1 + g r01) * (1 + g r23) := by
    rw [sum_quad _ _ _ (by decide) (by decide) (by decide), map_one, map_mul]
    simp only [add_mul, mul_add, mul_one, one_mul]
    abel
  have cols : ∑ w ∈ quad c02 c13, permSign w • g w = (1 - g c02) * (1 - g c13) := by
    rw [sum_quad _ _ _ (by decide) (by decide) (by decide), permSign_one, permSign_mul,
      permSign_swap (by decide : (0 : Fin 4) ≠ 2), permSign_swap (by decide : (1 : Fin 4) ≠ 3),
      map_one, map_mul]
    simp only [neg_mul_neg, one_mul, one_smul, negative_scalar, sub_mul, mul_sub, mul_one]
    abel
  rw [rc, hooks_S, rows_S, cols_S, rows, cols]
  simp only [mul_assoc]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev p (i : Fin 3) : W := CompatFiniteModel.swap i
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem parabolic_six :
    parabolicPerms = {1, p 0, p 1, p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0} := by
  ext w
  simp only [parabolicPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (by decide : ∀ w : W, w 3 = 3 ↔
    w ∈ ({1, p 0, p 1, p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0} : Finset W)) w

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem parabolic_sum {M : Type*} [AddCommMonoid M] (f : W → M) :
    ∑ w ∈ parabolicPerms, f w =
      f 1 + f (p 0) + f (p 1) + f (p 0 * p 1) + f (p 1 * p 0) + f (p 0 * p 1 * p 0) := by
  rw [parabolic_six]
  rw [Finset.sum_insert (by decide : (1 : W) ∉ {p 0, p 1, p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0}),
    Finset.sum_insert (by decide : p 0 ∉ {p 1, p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0}),
    Finset.sum_insert (by decide : p 1 ∉ {p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0}),
    Finset.sum_insert (by decide : p 0 * p 1 ∉ {p 1 * p 0, p 0 * p 1 * p 0}),
    Finset.sum_pair (by decide : p 1 * p 0 ≠ p 0 * p 1 * p 0)]
  simp only [add_assoc]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def antisymmetrizer {D : Type*} [Ring D] (a b : D) : D :=
  1 - a - b + a * b + b * a - a * b * a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def symmetrizer {D : Type*} [Ring D] (a b : D) : D :=
  1 + a + b + a * b + b * a + a * b * a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem sign_p (i : Fin 3) : permSign (p i) = -1 :=
  permSign_swap (by
    intro h
    have := congrArg Fin.val h
    simp at this)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem expand_A (g : W →* E) (g_p : ∀ i, g (p i) = CompatMatrixObstruction.S i) : A g = antisymmetrizer (CompatMatrixObstruction.S 0) (CompatMatrixObstruction.S 1) := by
  rw [A, parabolic_sum, antisymmetrizer]
  simp only [permSign_one, permSign_mul, sign_p, neg_mul_neg, one_mul, map_one, map_mul,
    g_p, one_smul, negative_scalar, sub_eq_add_neg]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem expand_B (g : W →* E) (g_p : ∀ i, g (p i) = CompatMatrixObstruction.S i) : B g = symmetrizer (CompatMatrixObstruction.S 0) (CompatMatrixObstruction.S 1) := by
  rw [B, parabolic_sum, symmetrizer]
  simp only [map_one, map_mul, g_p]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem expand_t (g : W →* E) (g_p : ∀ i, g (p i) = CompatMatrixObstruction.S i) : g t = CompatMatrixObstruction.S 0 * CompatMatrixObstruction.S 1 * CompatMatrixObstruction.S 2 * CompatMatrixObstruction.S 1 * CompatMatrixObstruction.S 0 := by
  rw [show t = p 0 * p 1 * p 2 * p 1 * p 0 by decide]
  simp only [map_mul, g_p]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem expand_c02 (g : W →* E) (g_p : ∀ i, g (p i) = CompatMatrixObstruction.S i) : g c02 = CompatMatrixObstruction.S 0 * CompatMatrixObstruction.S 1 * CompatMatrixObstruction.S 0 := by
  rw [show c02 = p 0 * p 1 * p 0 by decide]
  simp only [map_mul, g_p]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem expand_c13 (g : W →* E) (g_p : ∀ i, g (p i) = CompatMatrixObstruction.S i) : g c13 = CompatMatrixObstruction.S 1 * CompatMatrixObstruction.S 2 * CompatMatrixObstruction.S 1 := by
  rw [show c13 = p 1 * p 2 * p 1 by decide]
  simp only [map_mul, g_p]


open CompatSparseCertificate in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rcT_eq (g : W →* E) (g_p : ∀ i, g (p i) = CompatMatrixObstruction.S i) :
    rc g shapeT T = tOp := by
  rw [rc_T, expand_t g g_p, expand_A g g_p]
  simp only [tOp, tNumerator, tC, aC, realize_mul, realize_add, realize_sub,
    realize_one, antisymmetrizer]
  rfl

open CompatSparseCertificate in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rcR_eq (g : W →* E) (g_p : ∀ i, g (p i) = CompatMatrixObstruction.S i) :
    rc g shapeR R = rOp := by
  rw [rc_R, expand_t g g_p, expand_B g g_p]
  simp only [rOp, rNumerator, tC, bC, realize_mul, realize_add, realize_sub,
    realize_one, symmetrizer]
  rfl

open CompatSparseCertificate in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rcS_eq (g : W →* E) (g_p : ∀ i, g (p i) = CompatMatrixObstruction.S i) :
    rc g shapeS CompatTableaux.S = sOp := by
  rw [rc_S, expand_c02 g g_p, expand_c13 g g_p,
    show g r01 = CompatMatrixObstruction.S 0 from g_p 0,
    show g r23 = CompatMatrixObstruction.S 2 from g_p 2]
  simp only [sOp, sNumerator, sLeft, sNext, sPrev, sRight, realize_mul, realize_add,
    realize_sub, realize_one]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem filter_rows (shape : CompatTableaux.Shape) (U : Std 4 shape) :
    @Finset.filter W (fun w => w ∈ rows U) (Classical.decPred _) Finset.univ =
      rowPerms shape U.val := by
  ext w
  rw [mem_rowPerms]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ i, rowIndex (U.val.symm (w i)) = rowIndex (U.val.symm i)) ↔ _
  constructor
  · intro h i
    exact congrArg Fin.val (h i)
  · intro h i
    exact Fin.ext (h i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem filter_cols (shape : CompatTableaux.Shape) (U : Std 4 shape) :
    @Finset.filter W (fun w => w ∈ cols U) (Classical.decPred _) Finset.univ =
      colPerms shape U.val := by
  ext w
  rw [mem_colPerms]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ i, colIndex (U.val.symm (w i)) = colIndex (U.val.symm i)) ↔ _
  constructor
  · intro h i
    exact congrArg Fin.val (h i)
  · intro h i
    exact Fin.ext (h i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem mapped_rowColumn (perm : W →* H 4) (shape : CompatTableaux.Shape)
    (U : Std 4 shape) :
    CompatQuotientModel.representation (rowColumn 4 perm shape U) =
      rc (CompatQuotientModel.representation.toMonoidHom.comp perm) shape U.val := by
  simp only [rowColumn, filter_rows, filter_cols, rc, hookProduct,
    map_smul, map_mul, map_sum, permSign, MonoidHom.comp_apply]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem images (perm : W →* H 4)
    (hp : ∀ i : Fin 3, perm (adjacent 4 i) = s 4 i) :
    CompatQuotientModel.representation (rowColumn 4 perm shapeT stdT) = tOp ∧
    CompatQuotientModel.representation (rowColumn 4 perm shapeS stdS) = sOp ∧
    CompatQuotientModel.representation (rowColumn 4 perm shapeR stdR) = rOp := by
  let g : W →* E := CompatQuotientModel.representation.toMonoidHom.comp perm
  have hgen (i : Fin 3) : g (p i) = CompatMatrixObstruction.S i := by
    change CompatQuotientModel.representation (perm (adjacent 4 i)) = _
    rw [hp, CompatQuotientModel.representation_s]
  exact ⟨(mapped_rowColumn perm _ _).trans (rcT_eq g hgen),
    (mapped_rowColumn perm _ _).trans (rcS_eq g hgen),
    (mapped_rowColumn perm _ _).trans (rcR_eq g hgen)⟩

end
end CompatYoungImages
/- END YoungImages.lean -/

/- BEGIN compatibility source CompatDisproof.lean; SHA256 c0e8d1985a365bac9427cbff0d0ad1ea38533397f1e4b88dec135ad6bb3bf926 -/
/- Full all-size MO469530 disproof in the declared normalized row-column
 convention. All complex polynomials F, with no degree bound, are covered
 by the cyclic-commutant certificate in an actual representation of the
 seven-relator source quotient. No Coxeter/PBW package is imported. -/
namespace CompatFinal
noncomputable section
open OMA.S_mo_469530 CompatTableaux

theorem not_Crc : ¬ Crc := by
  intro hC
  obtain ⟨perm, dot, hGen, collapses⟩ := hC 4 (by decide)
  have hTS : OMA.S_mo_469530.cover 4 shapeT shapeS := official_cover _ _ coverTS
  have hSR : OMA.S_mo_469530.cover 4 shapeS shapeR := official_cover _ _ coverSR
  obtain ⟨F, hF⟩ := collapses shapeT shapeS shapeR hTS hSR stdT stdS stdR
    (MvPolynomial.X 0) (MvPolynomial.X 0)
  obtain ⟨imT, imS, imR⟩ := CompatYoungImages.images perm hGen.1
  have mapped := congrArg CompatQuotientModel.representation hF
  simp only [map_mul, imT, imS, imR, hGen.2 0,
    CompatQuotientModel.representation_x] at mapped
  exact CompatMatrixObstruction.separates _
    (CompatQuotientModel.polynomial_mem dot hGen.2 F) mapped

end
end CompatFinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469530.main) := CompatFinal.not_Crc
/- END CompatDisproof.lean -/
