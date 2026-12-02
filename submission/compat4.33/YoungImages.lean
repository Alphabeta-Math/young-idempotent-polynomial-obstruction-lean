import TableauData
import QuotientModel
import Mathlib.Tactic.Abel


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
