import Proofs.CoinvariantModel
import Proofs.CyclicCommutantSpanning
import Proofs.TableauRowColumnStabilizers
import Proofs.DominanceOnPartitions
import Proofs.DegenerateAffineHeckeAlgebra
namespace RowColumnCertificate
open scoped BigOperators
open DegenerateAffineHeckeAlgebra
noncomputable section

/- Manuscript (6) and Theorem 1, step 1, (7). Reuse the local tableau and
   stabilizer argument from the sibling parabolic proof. This version
   uses only the tableau and Hecke presentation suppliers. -/
abbrev H := DegenerateAffineHeckeAlgebra.Quotient Complex 4
abbrev W := Equiv.Perm (Fin 4)
abbrev g := permutation Complex 4
abbrev poly := polynomial Complex 4
def parabolicPerms : Finset W := Finset.univ.filter (fun w : W => w 3 = 3)
def permSign (w : W) : Complex := ((Equiv.Perm.sign w : Int) : Complex)
def A : H := ∑ w ∈ parabolicPerms, permSign w • g w
def B : H := ∑ w ∈ parabolicPerms, g w

abbrev Shape := { μ : YoungDiagram // YoungDiagram.card μ = 4 }
abbrev Cells (shape : Shape) := { c : Nat × Nat // c ∈ shape.1.cells }

def shapeT : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), by decide⟩
def shapeS : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), by decide⟩
def shapeR : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), by decide⟩

abbrev cellsT : Fin 4 → Nat × Nat := ![(0, 0), (1, 0), (2, 0), (0, 1)]
abbrev cellsS : Fin 4 → Nat × Nat := ![(0, 0), (0, 1), (1, 0), (1, 1)]
abbrev cellsR : Fin 4 → Nat × Nat := ![(0, 0), (0, 1), (0, 2), (1, 0)]

def cell (shape : Shape) (U : StandardYoungTableau.1 4 shape) (i : Fin 4) :
    Nat × Nat := (U.symm i).val

def tableau (shape : Shape) (c : Fin 4 → Nat × Nat)
    (hc : ∀ i, c i ∈ shape.1.cells) (hi : Function.Injective c) :
    StandardYoungTableau.1 4 shape :=
  (Equiv.ofBijective (fun i => (⟨c i, hc i⟩ : Cells shape))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hi (congrArg Subtype.val h),
        by rw [Fintype.card_fin, Fintype.card_coe]; exact shape.2.symm⟩)).symm

def T : StandardYoungTableau.1 4 shapeT :=
  tableau shapeT cellsT (by decide) (by decide)
def S : StandardYoungTableau.1 4 shapeS :=
  tableau shapeS cellsS (by decide) (by decide)
def R : StandardYoungTableau.1 4 shapeR :=
  tableau shapeR cellsR (by decide) (by decide)

private theorem standard_of_cells (shape : Shape) (U : StandardYoungTableau.1 4 shape)
    (c : Fin 4 → Nat × Nat) (hc : cell shape U = c)
    (hrow : ∀ a b, (c b).1 = (c a).1 → (c b).2 = (c a).2 + 1 → a < b)
    (hcol : ∀ a b, (c b).1 = (c a).1 + 1 → (c b).2 = (c a).2 → a < b) :
    StandardYoungTableau.2.1 4 shape U := by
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

theorem standard_T : StandardYoungTableau.2.1 4 shapeT T :=
  standard_of_cells shapeT T cellsT rfl (by decide) (by decide)
theorem standard_S : StandardYoungTableau.2.1 4 shapeS S :=
  standard_of_cells shapeS S cellsS rfl (by decide) (by decide)
theorem standard_R : StandardYoungTableau.2.1 4 shapeR R :=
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

def rowPerms (shape : Shape) (U : StandardYoungTableau.1 4 shape) : Finset W :=
  @Finset.filter W (fun w => w ∈ (TableauRowColumnStabilizers 4 shape U).2.2.1)
    (Classical.decPred _) Finset.univ

def colPerms (shape : Shape) (U : StandardYoungTableau.1 4 shape) : Finset W :=
  @Finset.filter W (fun w => w ∈ (TableauRowColumnStabilizers 4 shape U).2.2.2.1)
    (Classical.decPred _) Finset.univ

def rc (shape : Shape) (U : StandardYoungTableau.1 4 shape) : H :=
  ((hookProduct shape : Complex)⁻¹) •
    ((∑ w ∈ rowPerms shape U, g w) * (∑ w ∈ colPerms shape U, permSign w • g w))

-- The checked stabilizer definition gives coordinate preservation on the
-- inverse labeling. Keep the filters symbolic until this membership step.
private theorem mem_rowPerms (shape : Shape) (U : StandardYoungTableau.1 4 shape) (w : W) :
    w ∈ rowPerms shape U ↔ ∀ i, (cell shape U (w i)).1 = (cell shape U i).1 := by
  simp only [rowPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i
    exact congrArg Fin.val (h i)
  · intro h i
    exact Fin.ext (h i)

private theorem mem_colPerms (shape : Shape) (U : StandardYoungTableau.1 4 shape) (w : W) :
    w ∈ colPerms shape U ↔ ∀ i, (cell shape U (w i)).2 = (cell shape U i).2 := by
  simp only [colPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i
    exact congrArg Fin.val (h i)
  · intro h i
    exact Fin.ext (h i)

abbrev t : W := Equiv.swap 0 3
abbrev r01 : W := Equiv.swap 0 1
abbrev r23 : W := Equiv.swap 2 3
abbrev c02 : W := Equiv.swap 0 2
abbrev c13 : W := Equiv.swap 1 3

private def quad (u v : W) : Finset W := {1, u, v, u * v}

private theorem rows_T : rowPerms shapeT T = {1, t} := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsT (w i)).1 = (cellsT i).1) ↔ w ∈ ({1, t} : Finset W)
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsT (w i)).1 = (cellsT i).1) ↔
    w ∈ ({1, t} : Finset W)) w

private theorem cols_T : colPerms shapeT T = parabolicPerms := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsT (w i)).2 = (cellsT i).2) ↔ w ∈ parabolicPerms
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsT (w i)).2 = (cellsT i).2) ↔
    w ∈ parabolicPerms) w

private theorem rows_R : rowPerms shapeR R = parabolicPerms := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsR (w i)).1 = (cellsR i).1) ↔ w ∈ parabolicPerms
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsR (w i)).1 = (cellsR i).1) ↔
    w ∈ parabolicPerms) w

private theorem cols_R : colPerms shapeR R = {1, t} := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsR (w i)).2 = (cellsR i).2) ↔ w ∈ ({1, t} : Finset W)
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsR (w i)).2 = (cellsR i).2) ↔
    w ∈ ({1, t} : Finset W)) w

private theorem rows_S : rowPerms shapeS S = quad r01 r23 := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsS (w i)).1 = (cellsS i).1) ↔ w ∈ quad r01 r23
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsS (w i)).1 = (cellsS i).1) ↔
    w ∈ quad r01 r23) w

private theorem cols_S : colPerms shapeS S = quad c02 c13 := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsS (w i)).2 = (cellsS i).2) ↔ w ∈ quad c02 c13
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsS (w i)).2 = (cellsS i).2) ↔
    w ∈ quad c02 c13) w

private theorem sum_quad {M : Type*} [AddCommMonoid M] (f : W → M) (u v : W)
    (h₁ : 1 ∉ ({u, v, u * v} : Finset W))
    (hu : u ∉ ({v, u * v} : Finset W)) (hv : v ≠ u * v) :
    ∑ w ∈ quad u v, f w = f 1 + f u + f v + f (u * v) := by
  rw [quad, Finset.sum_insert h₁, Finset.sum_insert hu, Finset.sum_pair hv]
  simp only [add_assoc]

private theorem permSign_one : permSign 1 = 1 := by simp [permSign]
private theorem permSign_swap {i j : Fin 4} (h : i ≠ j) : permSign (Equiv.swap i j) = -1 := by
  simp [permSign, Equiv.Perm.sign_swap h]

private theorem permSign_mul (u v : W) : permSign (u * v) = permSign u * permSign v := by
  simp [permSign, Equiv.Perm.sign_mul]

-- Manuscript §2, Theorem 1, step 1, equation (7).
theorem rc_T : rc shapeT T = ((8 : Complex)⁻¹) • ((1 + g t) * A) := by
  rw [rc, hooks_T, rows_T, cols_T, A, Finset.sum_pair (by decide : (1 : W) ≠ t), map_one]
  rfl

theorem rc_R : rc shapeR R = ((8 : Complex)⁻¹) • (B * (1 - g t)) := by
  rw [rc, hooks_R, rows_R, cols_R, B, Finset.sum_pair (by decide : (1 : W) ≠ t),
    permSign_one, permSign_swap (by decide : (0 : Fin 4) ≠ 3), map_one, one_smul, neg_one_smul,
    sub_eq_add_neg]
  rfl

theorem rc_S : rc shapeS S = ((12 : Complex)⁻¹) •
    ((1 + g r01) * (1 + g r23) * (1 - g c02) * (1 - g c13)) := by
  have rows : ∑ w ∈ quad r01 r23, g w = (1 + g r01) * (1 + g r23) := by
    rw [sum_quad _ _ _ (by decide) (by decide) (by decide), map_one, map_mul]
    simp only [add_mul, mul_add, mul_one, one_mul]
    abel
  have cols : ∑ w ∈ quad c02 c13, permSign w • g w = (1 - g c02) * (1 - g c13) := by
    rw [sum_quad _ _ _ (by decide) (by decide) (by decide), permSign_one, permSign_mul,
      permSign_swap (by decide : (0 : Fin 4) ≠ 2), permSign_swap (by decide : (1 : Fin 4) ≠ 3),
      map_one, map_mul]
    simp only [neg_mul_neg, one_mul, one_smul, neg_one_smul, sub_mul, mul_sub, mul_one]
    abel
  rw [rc, hooks_S, rows_S, cols_S, rows, cols]
  simp only [mul_assoc]
  rfl


/- The parabolic words list S₃ in adjacent generators. Their products use
   the source convention that the rightmost factor acts first. -/
private abbrev p (i : Fin 3) : W := CoinvariantModel.swap i
private abbrev r (i : Fin 3) : H := reflection Complex (d := 4) i

private theorem g_p (i : Fin 3) : g (p i) = r i :=
  permutation_adjacent Complex 4 i

private theorem parabolic_six :
    parabolicPerms = {1, p 0, p 1, p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0} := by
  ext w
  simp only [parabolicPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (by decide : ∀ w : W, w 3 = 3 ↔
    w ∈ ({1, p 0, p 1, p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0} : Finset W)) w

private theorem parabolic_sum {M : Type*} [AddCommMonoid M] (f : W → M) :
    ∑ w ∈ parabolicPerms, f w =
      f 1 + f (p 0) + f (p 1) + f (p 0 * p 1) + f (p 1 * p 0) + f (p 0 * p 1 * p 0) := by
  rw [parabolic_six]
  rw [Finset.sum_insert (by decide : (1 : W) ∉ {p 0, p 1, p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0}),
    Finset.sum_insert (by decide : p 0 ∉ {p 1, p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0}),
    Finset.sum_insert (by decide : p 1 ∉ {p 0 * p 1, p 1 * p 0, p 0 * p 1 * p 0}),
    Finset.sum_insert (by decide : p 0 * p 1 ∉ {p 1 * p 0, p 0 * p 1 * p 0}),
    Finset.sum_pair (by decide : p 1 * p 0 ≠ p 0 * p 1 * p 0)]
  simp only [add_assoc]

private def antisymmetrizer {D : Type*} [Ring D] (a b : D) : D :=
  1 - a - b + a * b + b * a - a * b * a

private def symmetrizer {D : Type*} [Ring D] (a b : D) : D :=
  1 + a + b + a * b + b * a + a * b * a

private theorem sign_p (i : Fin 3) : permSign (p i) = -1 :=
  permSign_swap (by
    intro h
    have := congrArg Fin.val h
    simp at this)

private theorem expand_A : A = antisymmetrizer (r 0) (r 1) := by
  rw [A, parabolic_sum, antisymmetrizer]
  simp only [permSign_one, permSign_mul, sign_p, neg_mul_neg, one_mul, map_one, map_mul,
    g_p, one_smul, neg_one_smul, sub_eq_add_neg]

private theorem expand_B : B = symmetrizer (r 0) (r 1) := by
  rw [B, parabolic_sum, symmetrizer]
  simp only [map_one, map_mul, g_p]

private theorem expand_t : g t = r 0 * r 1 * r 2 * r 1 * r 0 := by
  rw [show t = p 0 * p 1 * p 2 * p 1 * p 0 by decide]
  simp only [map_mul, g_p]

private theorem expand_c02 : g c02 = r 0 * r 1 * r 0 := by
  rw [show c02 = p 0 * p 1 * p 0 by decide]
  simp only [map_mul, g_p]

private theorem expand_c13 : g c13 = r 1 * r 2 * r 1 := by
  rw [show c13 = p 1 * p 2 * p 1 by decide]
  simp only [map_mul, g_p]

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

private theorem combination_eq_sum {M : Type*} [AddCommGroup M]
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
  change combination (fun l => if i = l then 1 else 0)
    ((B j).flatMap fun (l, c) => colScale c (A l)) = _
  rw [Matrix.mul_apply, combination_mul, combination_eq_sum]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem matrix_add (A B : ColumnMatrix) : matrix (cadd A B) = matrix A + matrix B := by
  ext i j
  exact combination_append _ _ _

private theorem matrix_neg (A : ColumnMatrix) : matrix (cneg A) = -matrix A := by
  ext i j
  change combination _ (colScale (-1) (A j)) = -combination _ (A j)
  rw [combination_scale, neg_one_zsmul]

private theorem matrix_one : matrix cone = 1 := by
  ext i j
  simp [matrix, cone, coefficients, combination, Matrix.one_apply]

private theorem matrix_pow (A : ColumnMatrix) (n : Nat) : matrix (cpow A n) = matrix A ^ n := by
  induction n with
  | zero => simp [cpow, matrix_one]
  | succ n ih => rw [cpow, matrix_mul, ih, pow_succ]

end

section
open CoinvariantModel
local infixl:70 " ⊙ " => cmul
local infixl:65 " ⊕ " => cadd

private def csub (a b : ColumnMatrix) : ColumnMatrix := a ⊕ cneg b
local infixl:65 " ⊖ " => csub

private theorem matrix_sub (a b : ColumnMatrix) :
    matrix (a ⊖ b) = matrix a - matrix b := by
  rw [csub, matrix_add, matrix_neg, sub_eq_add_neg]

private abbrev sC := reflectionColumn
private abbrev zC := dotColumn
private def tC : ColumnMatrix := sC 0 ⊙ sC 1 ⊙ sC 2 ⊙ sC 1 ⊙ sC 0
private def aC : ColumnMatrix :=
  cone ⊖ sC 0 ⊖ sC 1 ⊕ (sC 0 ⊙ sC 1) ⊕ (sC 1 ⊙ sC 0) ⊖ (sC 0 ⊙ sC 1 ⊙ sC 0)
private def bC : ColumnMatrix :=
  cone ⊕ sC 0 ⊕ sC 1 ⊕ (sC 0 ⊙ sC 1) ⊕ (sC 1 ⊙ sC 0) ⊕ (sC 0 ⊙ sC 1 ⊙ sC 0)

private def tNumerator : ColumnMatrix := (cone ⊕ tC) ⊙ aC
private def rNumerator : ColumnMatrix := bC ⊙ (cone ⊖ tC)
private def sNumerator : ColumnMatrix :=
  (cone ⊕ sC 0) ⊙ (cone ⊕ sC 2) ⊙ (cone ⊖ (sC 0 ⊙ sC 1 ⊙ sC 0)) ⊙
    (cone ⊖ (sC 1 ⊙ sC 2 ⊙ sC 1))

private def mC (k : Fin 24) : ColumnMatrix :=
  let (a, b, c) := exponents k
  cpow (zC 1) a.val ⊙ cpow (zC 2) b.val ⊙ cpow (zC 3) c.val

private def lNumerator (k : Fin 24) : ColumnMatrix := tNumerator ⊙ mC k ⊙ rNumerator
private def wNumerator : ColumnMatrix := tNumerator ⊙ zC 0 ⊙ sNumerator ⊙ zC 0 ⊙ rNumerator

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

section
open CoinvariantModel

private abbrev E := Module.End Complex V
private abbrev ρ := CoinvariantModel.representation
private abbrev lmul := Algebra.lmul Complex V
private abbrev Z (i : Fin 4) : E := lmul (q (z i))
private abbrev M (k : Fin 24) : E := lmul (q (monomial k))
private abbrev eT := rc shapeT T
private abbrev eS := rc shapeS S
private abbrev eR := rc shapeR R
private abbrev x (i : Fin 4) : H := dot Complex i
private abbrev L (k : Fin 24) : E := ρ eT * M k * ρ eR
private abbrev target : H := eT * x 0 * eS * x 0 * eR
private abbrev targetOp : E := ρ target

private def transfer : Matrix (Fin 24) (Fin 24) ℤ →+* E :=
  (Matrix.toLinAlgEquiv basis).toRingHom.comp ((Int.castRingHom Complex).mapMatrix)

private def realize (a : ColumnMatrix) : E := transfer (matrix a)

private theorem realizeZ (i : Fin 4) : realize (dotColumn i) = Z i := dot_action i

private theorem realizeS (i : Fin 3) : realize (reflectionColumn i) = ρ (r i) :=
  (reflection_action i).trans (representation_reflection i).symm

private theorem realizeT : ρ eT = (8 : Complex)⁻¹ • realize tNumerator := by
  rw [rc_T, expand_t, expand_A, antisymmetrizer]
  simp only [tNumerator, tC, aC, realize, matrix_mul, matrix_add, matrix_sub, matrix_one,
    map_mul, map_add, map_sub, map_one, map_smul, ← realize, realizeS]

private theorem realizeR : ρ eR = (8 : Complex)⁻¹ • realize rNumerator := by
  rw [rc_R, expand_t, expand_B, symmetrizer]
  simp only [rNumerator, tC, bC, realize, matrix_mul, matrix_add, matrix_sub, matrix_one,
    map_mul, map_add, map_sub, map_one, map_smul, ← realize, realizeS]

private theorem realizeMid : ρ eS = (12 : Complex)⁻¹ • realize sNumerator := by
  rw [rc_S, expand_c02, expand_c13, show g r01 = r 0 from g_p 0, show g r23 = r 2 from g_p 2]
  simp only [sNumerator, realize, matrix_mul, matrix_add, matrix_sub, matrix_one,
    map_mul, map_add, map_sub, map_one, map_smul, ← realize, realizeS]

private theorem realizeM (k : Fin 24) : realize (mC k) = M k := by
  change realize (mC k) = (lmul.comp q) (monomial k)
  simp only [mC, artin, realize, matrix_mul, matrix_pow, map_mul, map_pow,
    ← realize, realizeZ, AlgHom.comp_apply]

private theorem realizeL (k : Fin 24) :
    L k = (64 : Complex)⁻¹ • realize (lNumerator k) := by
  change ρ eT * M k * ρ eR = _
  rw [realizeT, realizeR, ← realizeM]
  simp only [lNumerator, realize, matrix_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  norm_num

private theorem realizeW : targetOp = (768 : Complex)⁻¹ • realize wNumerator := by
  change ρ (eT * x 0 * eS * x 0 * eR) = _
  simp only [map_mul, realizeT, realizeR, realizeMid, representation_dot]
  change ((8 : Complex)⁻¹ • realize tNumerator) * (- Z 0) *
    ((12 : Complex)⁻¹ • realize sNumerator) * (- Z 0) *
    ((8 : Complex)⁻¹ • realize rNumerator) = _
  rw [← realizeZ]
  simp only [wNumerator, realize, matrix_mul, map_mul, mul_neg, neg_mul, neg_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  norm_num

private def entry (j : Fin 5) : E →ₗ[Complex] Complex :=
  (basis.coord (outIndex j)).comp (LinearMap.applyₗ (R := Complex) (basis (inIndex j)))

private def v : E →ₗ[Complex] (Fin 5 → Complex) := LinearMap.pi entry
private def weights : Fin 5 → Complex := ![-169, -209, -2, 32, 39]
private def ell : E →ₗ[Complex] Complex := ∑ j, weights j • entry j

private theorem entry_realize (a : ColumnMatrix) (j : Fin 5) :
    entry j (realize a) = (selected a j : Complex) := by
  change basis.repr ((Matrix.toLinAlgEquiv basis ((Int.castRingHom Complex).mapMatrix (matrix a)))
    (basis (inIndex j))) (outIndex j) = _
  rw [← LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_toLinAlgEquiv]
  rfl

private def table : Fin 4 → Fin 5 → Complex :=
  ![![1/4, -1/8, -1/16, 1/2, 0], ![-1/16, 0, -1/32, 1/8, -3/8],
    ![1/16, -1/8, 1/32, 1/8, -1/2], ![-3/16, 1/8, -1/32, -15/16, 5/8]]
private def targetEntries : Fin 5 → Complex := ![1/8, -1/8, 0, 1/4, -1/4]

private theorem normalize_table (c : Fin 4) (j : Fin 5) :
    (64 : Complex)⁻¹ * (tableNumerator c j : Complex) = table c j := by
  fin_cases c <;> fin_cases j <;> norm_num [tableNumerator, table]

private theorem normalize_target (j : Fin 5) :
    (768 : Complex)⁻¹ * (targetNumerator j : Complex) = targetEntries j := by
  fin_cases j <;> norm_num [targetNumerator, targetEntries]

private theorem v_L (k : Fin 24) :
    v (L k) = if (exponents k).1 = 1 ∧ (exponents k).2.1 = 2 then table (exponents k).2.2 else 0 := by
  funext j
  change entry j (L k) = _
  rw [realizeL, map_smul, entry_realize, lNumerator_check]
  split_ifs <;> simp [normalize_table]

private theorem v_target : v targetOp = targetEntries := by
  funext j
  change entry j targetOp = _
  rw [realizeW, map_smul, entry_realize, wNumerator_check]
  exact normalize_target j

private theorem ell_read (U : E) : ell U = ∑ j, weights j * v U j := by
  simp only [ell, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

private theorem ell_table (c : Fin 4) : ∑ j, weights j * table c j = 0 := by
  fin_cases c <;> norm_num [Fin.sum_univ_succ, table, weights]

private theorem ell_L (k : Fin 24) : ell (L k) = 0 := by
  rw [ell_read, v_L]
  split_ifs with h
  · exact ell_table _
  · simp

private theorem ell_target : ell targetOp = 13/4 := by
  rw [ell_read, v_target]
  norm_num [Fin.sum_univ_succ, weights, targetEntries]

end

end
end RowColumnCertificate
