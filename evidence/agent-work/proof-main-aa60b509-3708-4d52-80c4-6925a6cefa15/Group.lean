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

end
end RowColumnCertificate
