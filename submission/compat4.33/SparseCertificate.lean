import FiniteModel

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
