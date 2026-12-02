import Proofs.CoinvariantModel
import Proofs.CyclicCommutantSpanning
import Proofs.TableauRowColumnStabilizers
import Proofs.DominanceOnPartitions
import Proofs.DegenerateAffineHeckeAlgebra

set_option maxHeartbeats 2000000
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
private theorem classical_parabolic :
    @Finset.filter W (fun w => w 3 = 3) (Classical.decPred _) Finset.univ = parabolicPerms :=
  Finset.filter_congr_decidable _ _ _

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


private def shapeBottom : Shape := ⟨YoungDiagram.ofRowLens [1, 1, 1, 1] (by decide), by decide⟩
private def shapeTop : Shape := ⟨YoungDiagram.ofRowLens [4] (by decide), by decide⟩

private theorem classifyLists (l : List ℕ) (hs : l.SortedGE)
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

private theorem classifyShapes (d : Shape) :
    d = shapeBottom ∨ d = shapeT ∨ d = shapeS ∨ d = shapeR ∨ d = shapeTop := by
  have hs := classifyLists d.val.rowLens d.val.rowLens_sorted d.val.pos_of_mem_rowLens
    (d.val.sum_rowLens_eq_card.trans d.property)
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

private def rowPrefix (d : Shape) (k : Nat) := ∑ i ∈ Finset.range k, d.val.rowLen i
private def strictDom (d e : Shape) := d ≠ e ∧ ∀ k, rowPrefix d k ≤ rowPrefix e k
private def cover (d e : Shape) := strictDom d e ∧ ¬ ∃ f, strictDom d f ∧ strictDom f e

/- The five decreasing positive row lists exhaust size four. The registered
   dominance endpoint gives the common rowPrefix total after the last row. -/
private theorem shortDom (d e : Shape) (hd : d.val.rowLens.length ≤ 4)
    (he : e.val.rowLens.length ≤ 4) (hne : d ≠ e)
    (h : ∀ k : Fin 4, rowPrefix d k.val ≤ rowPrefix e k.val) : strictDom d e := by
  refine ⟨hne, fun k => ?_⟩
  by_cases hk : k < 4
  · exact h ⟨k, hk⟩
  · have full := (DominanceOnPartitions 4).2.property.2.2.2.2
    have h₁ := full d k (hd.trans (Nat.le_of_not_gt hk))
    have h₂ := full e k (he.trans (Nat.le_of_not_gt hk))
    change rowPrefix d k = 4 at h₁
    change rowPrefix e k = 4 at h₂
    rw [h₁, h₂]

private theorem length_shape {w : List ℕ} (hw : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w hw).rowLens.length = w.length :=
  YoungDiagram.rowLens_length_ofRowLens hp

private theorem coverTS : cover shapeT shapeS := by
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

private theorem coverSR : cover shapeS shapeR := by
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

private theorem coefficients_eq (xs : Column) (k : Fin 24) :
    coefficients xs k = combination (fun l => if k = l then (1 : ℤ) else 0) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨l, c⟩ := p
    change c • (if k = l then (1 : ℤ) else 0) + coefficients xs k =
      c • (if k = l then (1 : ℤ) else 0) + combination _ xs
    rw [ih]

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
  rw [Matrix.mul_apply]
  change coefficients (cmul A B j) i = ∑ k, coefficients (A k) i * coefficients (B j) k
  rw [coefficients_eq, cmul, combination_mul, combination_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Int.zsmul_eq_mul, coefficients_eq (A k) i]
  exact mul_comm _ _

private theorem matrix_add (A B : ColumnMatrix) : matrix (cadd A B) = matrix A + matrix B := by
  ext i j
  change coefficients (A j ++ B j) i = coefficients (A j) i + coefficients (B j) i
  simp only [coefficients_eq, combination_append]

private theorem matrix_neg (A : ColumnMatrix) : matrix (cneg A) = -matrix A := by
  ext i j
  change coefficients (colScale (-1) (A j)) i = -coefficients (A j) i
  simp only [coefficients_eq, combination_scale, neg_one_zsmul]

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
  rw [combine_act v (A *ᶜ B), combine_act v A, combine_act _ B]
  apply congrArg (fun f => combination f xs)
  funext k
  exact combination_mul v A (B k)

private theorem coeff_cmul (A B : ColumnMatrix) (i k : Fin 24) :
    coefficients ((A *ᶜ B) k) i = combination (fun l => coefficients (A l) i) (B k) := by
  simpa only [coefficients_eq, cmul] using
    combination_mul (fun l => if i = l then (1 : ℤ) else 0) A (B k)

private abbrev SameCoefficients (xs ys : Column) : Prop :=
  ∀ i : Fin 24, coefficients xs i = coefficients ys i

private theorem combine_congr (v : Fin 24 → ℤ) {xs ys : Column} (h : SameCoefficients xs ys) :
    combination v xs = combination v ys := by
  simp only [combination_eq_sum, h]

private theorem act_congr (A : ColumnMatrix) {xs ys : Column} (h : SameCoefficients xs ys) :
    SameCoefficients (act A xs) (act A ys) := by
  intro i
  simp only [coefficients_eq, combine_act]
  exact combine_congr _ h

private theorem same_trans {xs ys zs : Column} (h : SameCoefficients xs ys)
    (h' : SameCoefficients ys zs) : SameCoefficients xs zs :=
  fun i => (h i).trans (h' i)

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

private def tInner (i k : Fin 24) : ℤ :=
  if i = 0 then
    (![2, -3, 3, -1, 0, 2, -3, 1, -3, 2, 0, 0, 0, 1, -2, 1, 0, -1, 2, -1, 1, -1, 0, 0] :
      Fin 24 → ℤ) k
  else
    (![0, 0, 2, -1, 0, 1, -3, 1, -2, 3, -1, 1, 0, 1, -3, 2, 0, -1, 3, -2, 1, -2, 1, -1] :
      Fin 24 → ℤ) k

private theorem outIndex_cases (j : Fin 5) : outIndex j = 0 ∨ outIndex j = 1 :=
  (by decide : ∀ i : Fin 5, outIndex i = 0 ∨ outIndex i = 1) j

set_option maxRecDepth 10000 in
private theorem tInner_check (j : Fin 5) (k : Fin 24) :
    coefficients ((cone +ᶜ tC) k) (outIndex j) = tInner (outIndex j) k := by
  rcases outIndex_cases j with h | h
  · rw [h]
    clear j h
    fin_cases k <;> decide +kernel
  · rw [h]
    clear j h
    fin_cases k <;> decide +kernel

private theorem tOutput_check (j : Fin 5) (k : Fin 24) :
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
private theorem mid1_check (j : Fin 5) : SameCoefficients
    (act sRight (act (zC 0) (rInput j))) (mid1 j) := by
  fin_cases j <;> decide +kernel

private theorem mid2_check (j : Fin 5) : SameCoefficients (act sPrev (mid1 j)) (mid2 j) := by
  fin_cases j <;> decide +kernel

private theorem mid3_check (j : Fin 5) : SameCoefficients (act sNext (mid2 j)) (mid3 j) := by
  fin_cases j <;> decide +kernel

private theorem mid4_check (j : Fin 5) : SameCoefficients (act sLeft (mid3 j)) (mid4 j) := by
  fin_cases j <;> decide +kernel

private theorem mid_check (j : Fin 5) :
    SameCoefficients (act sNumerator (act (zC 0) (rInput j))) (mid4 j) := by
  intro i
  simp only [coefficients_eq, sNumerator, combine_act_mul]
  have h2 := same_trans (act_congr sPrev (mid1_check j)) (mid2_check j)
  have h3 := same_trans (act_congr sNext h2) (mid3_check j)
  simpa only [coefficients_eq] using same_trans (act_congr sLeft h3) (mid4_check j) i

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
      exact combine_congr _ (act_congr _ (mid_check j))
    _ = _ := by fin_cases j <;> decide +kernel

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

private theorem realize_mul (a b : ColumnMatrix) :
    realize (cmul a b) = realize a * realize b := by
  rw [realize, matrix_mul, map_mul]
  rfl

private theorem realize_add (a b : ColumnMatrix) :
    realize (cadd a b) = realize a + realize b := by
  rw [realize, matrix_add, map_add]
  rfl

private theorem realize_sub (a b : ColumnMatrix) :
    realize (csub a b) = realize a - realize b := by
  rw [realize, matrix_sub, map_sub]
  rfl

private theorem realize_one : realize cone = 1 := by
  rw [realize, matrix_one, map_one]

private theorem realize_pow (a : ColumnMatrix) (n : ℕ) :
    realize (cpow a n) = realize a ^ n := by
  rw [realize, matrix_pow, map_pow]
  rfl

private theorem realizeZ (i : Fin 4) : realize (dotColumn i) = Z i := dot_action i

private theorem realizeS (i : Fin 3) : realize (reflectionColumn i) = ρ (r i) :=
  (reflection_action i).trans (representation_reflection i).symm

private theorem realizeT : ρ eT = (8 : Complex)⁻¹ • realize tNumerator := by
  change ρ (rc shapeT T) = _
  rw [rc_T, expand_t, expand_A, antisymmetrizer]
  simp only [tNumerator, tC, aC, realize_mul, realize_add, realize_sub, realize_one,
    map_mul, map_add, map_sub, map_one, map_smul, realizeS]

private theorem realizeR : ρ eR = (8 : Complex)⁻¹ • realize rNumerator := by
  change ρ (rc shapeR R) = _
  rw [rc_R, expand_t, expand_B, symmetrizer]
  simp only [rNumerator, tC, bC, realize_mul, realize_add, realize_sub, realize_one,
    map_mul, map_add, map_sub, map_one, map_smul, realizeS]

private theorem realizeMid : ρ eS = (12 : Complex)⁻¹ • realize sNumerator := by
  change ρ (rc shapeS S) = _
  rw [rc_S, expand_c02, expand_c13, show g r01 = r 0 from g_p 0, show g r23 = r 2 from g_p 2]
  simp only [sNumerator, sLeft, sNext, sPrev, sRight, realize_mul, realize_add, realize_sub, realize_one,
    map_mul, map_add, map_sub, map_one, map_smul, realizeS]

private theorem realizeM (k : Fin 24) : realize (mC k) = M k := by
  change realize (mC k) = (lmul.comp q) (monomial k)
  simp only [mC, artin, realize_mul, realize_pow, map_mul, map_pow, AlgHom.comp_apply, realizeZ]

private theorem realizeL (k : Fin 24) :
    L k = (64 : Complex)⁻¹ • realize (lNumerator k) := by
  change ρ eT * M k * ρ eR = _
  rw [realizeT, realizeR, ← realizeM]
  simp only [lNumerator, realize_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show (8 : Complex)⁻¹ * 8⁻¹ = 64⁻¹ by norm_num]

private theorem realizeW : targetOp = (768 : Complex)⁻¹ • realize wNumerator := by
  change ρ (eT * x 0 * eS * x 0 * eR) = _
  simp only [map_mul, realizeT, realizeR, realizeMid, representation_dot]
  change ((8 : Complex)⁻¹ • realize tNumerator) * (- Z 0) *
    ((12 : Complex)⁻¹ • realize sNumerator) * (- Z 0) *
    ((8 : Complex)⁻¹ • realize rNumerator) = _
  rw [← realizeZ]
  simp only [wNumerator, realize_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show (8 : Complex)⁻¹ * (12⁻¹ * 8⁻¹) = 768⁻¹ by norm_num]
  apply congrArg (fun f : E => (768 : Complex)⁻¹ • f)
  have cancelSigns (a b c d : E) : a * (-b) * c * (-b) * d = a * b * c * b * d := by
    rw [mul_neg a b, neg_mul (a * b) c, neg_mul_neg]
  exact cancelSigns _ _ _ _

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

section
open CoinvariantModel

/- Manuscript Lemma 3. Reindex the actual Artin basis and use the constant
   vector to apply the registered cyclic-commutant spanning theorem.
   Polynomial induction deals with both the source sign and all degrees. -/
private theorem adjoin_polynomial (F : P) : ρ (poly F) ∈ Algebra.adjoin Complex (Set.range Z) := by
  let D := Algebra.adjoin Complex (Set.range Z)
  change ρ (poly F) ∈ D
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact D.algebraMap_mem c
  | add F G hF hG =>
    rw [map_add, map_add]
    exact D.add_mem hF hG
  | mul_X F j hF =>
    rw [map_mul, map_mul, polynomial_X, representation_dot]
    exact D.mul_mem hF (D.neg_mem (Algebra.subset_adjoin (Set.mem_range_self j)))

private theorem indexedSpan (F : P) :
    ∃ c : (Fin 2 × Fin 3 × Fin 4) → Complex,
      ρ (poly F) = ∑ a, c a • M (exponents.symm a) := by
  have hZ (i j : Fin 4) : Commute (Z i) (Z j) :=
    (Commute.all (q (z i)) (q (z j))).map lmul
  have hM (a : Fin 2 × Fin 3 × Fin 4) :
      Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val = M (exponents.symm a) := by
    change _ = (lmul.comp q) (monomial (exponents.symm a))
    simp only [artin, Equiv.apply_symm_apply, AlgHom.comp_apply, map_mul, map_pow]
  have hcyclic (a : Fin 2 × Fin 3 × Fin 4) :
      (Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val)
          ((basis.reindex exponents) (0, 0, 0)) = (basis.reindex exponents) a := by
    rw [hM a, Module.Basis.reindex_apply, Module.Basis.reindex_apply, basis_apply, basis_apply]
    have constant : monomial (exponents.symm (0, 0, 0)) = 1 := by
      simp [artin]
    rw [constant, map_one]
    exact mul_one _
  obtain ⟨c, hc⟩ := CyclicCommutantSpanning (basis.reindex exponents) Z hZ
    hcyclic _ (adjoin_polynomial F)
  exact ⟨c, by simpa only [hM] using hc⟩

/- MathOverflow 469530, “Some further observations”, applies the vanishing
   for a symmetric f to every multiple fg. Manuscript §4 gives the nonzero
   leading identity coefficient (x₁ - 2*x₂ + x₃)/18 of the three-strand
   column–hook sandwich and uses PBW to show that multiplication by the
   central x₁ + x₂ + x₃ preserves nonvanishing. The certificate instead
   applies the verified representation to an equality in the source algebra.
   https://mathoverflow.net/questions/469530 -/
private theorem ell_polynomial (F : P) :
    ell (ρ (eT * poly F * eR)) = 0 := by
  obtain ⟨c, hc⟩ := indexedSpan F
  let f : E →ₗ[Complex] Complex :=
    ell.comp ((LinearMap.mulRight Complex (ρ eR)).comp (LinearMap.mulLeft Complex (ρ eT)))
  change ell (ρ (eT * poly F * eR)) = _
  rw [map_mul ρ (eT * poly F) eR, map_mul ρ eT (poly F)]
  change f (ρ (poly F)) = _
  rw [hc, map_sum]
  exact Finset.sum_eq_zero fun a _ => by
    rw [map_smul]
    change c a • ell (L (exponents.symm a)) = _
    rw [ell_L, smul_zero]

private theorem target_ne (F : P) : target ≠ eT * poly F * eR := by
  intro h
  have h' := congrArg (fun a : H => ell (ρ a)) h
  change ell targetOp = ell (ρ (eT * poly F * eR)) at h'
  rw [ell_target, ell_polynomial] at h'
  norm_num at h'

end

end
end RowColumnCertificate

theorem RowColumnSeparatingCertificate : (
let P := MvPolynomial (Fin 4) Complex
let z : Fin 4 → P := MvPolynomial.X
let I : Ideal P :=
  Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.esymm (Fin 4) Complex (j.val + 1)))
let V := HasQuotient.Quotient P I
let q : AlgHom Complex P V := Ideal.Quotient.mkₐ Complex I
let exponents : Fin 24 ≃ (Fin 2 × Fin 3 × Fin 4) :=
  Equiv.trans (Equiv.symm (finProdFinEquiv : (Fin 2 × Fin 12) ≃ Fin 24))
    (Equiv.prodCongr (Equiv.refl (Fin 2))
      (Equiv.symm (finProdFinEquiv : (Fin 3 × Fin 4) ≃ Fin 12)))
let monomial := fun k : Fin 24 =>
  let (a, b, c) := exponents k
  z 1 ^ a.val * z 2 ^ b.val * z 3 ^ c.val
let D := DegenerateAffineHeckeAlgebra.{0} 4
let H := RingCon.Quotient (TwoSidedIdeal.ringCon D.1)
let x : Fin 4 → H :=
  fun j => D.2.1 (FreeAlgebra.ι Complex (Sum.inl j : Sum (Fin 4) (Fin 3)))
let s : Fin 3 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
let σ : Fin 3 → AlgHom Complex P P :=
  fun i => MvPolynomial.rename (Equiv.swap (Fin.castSucc i) (Fin.succ i))
let Shape := { d : YoungDiagram // YoungDiagram.card d = 4 }
let Tab := fun d : Shape =>
  { U : StandardYoungTableau.1 4 d // StandardYoungTableau.2.1 4 d U }
let layout := fun {d : Shape} (U : Tab d) (pos : Fin 4 → Nat × Nat) =>
  let e : { c : Nat × Nat // c ∈ YoungDiagram.cells d.val } ≃ Fin 4 := U.val
  ∀ k : Fin 4, (Equiv.symm e k).val = pos k
let strictDom := fun d e : Shape =>
  d ≠ e ∧ ∀ k : Nat,
    Finset.sum (Finset.range k) (YoungDiagram.rowLen d.val) ≤
      Finset.sum (Finset.range k) (YoungDiagram.rowLen e.val)
let cover := fun d e : Shape =>
  strictDom d e ∧ ¬ ∃ f : Shape, strictDom d f ∧ strictDom f e
let hook := fun d : Shape =>
  Finset.prod (YoungDiagram.cells d.val) (fun c =>
    (YoungDiagram.rowLen d.val c.1 - c.2) + (YoungDiagram.colLen d.val c.2 - c.1) - 1)
let G := Equiv.Perm (Fin 4)
let sumOver := fun (p : G → Prop) (f : G → H) => by
  classical
  exact Finset.sum (Finset.filter p Finset.univ) f
let signed := fun (g : MonoidHom G H) (w : G) =>
  ((Units.val (Equiv.Perm.sign w) : Int) : Complex) • g w
let rc := fun (g : MonoidHom G H) {d : Shape} (U : Tab d) =>
  let stabilizers := TableauRowColumnStabilizers 4 d U.val
  let rows := stabilizers.2.2.1
  let cols := stabilizers.2.2.2.1
  ((hook d : Complex)⁻¹) •
    (sumOver (fun w => w ∈ rows) (fun w => g w) *
      sumOver (fun w => w ∈ cols) (signed g))
∃ (dT dS dR : Shape) (T : Tab dT) (S : Tab dS) (R : Tab dR)
  (g : MonoidHom G H) (eval : AlgHom Complex P H)
  (basis : Module.Basis (Fin 24) Complex V)
  (dd : Fin 3 → Module.End Complex P) (ρ : AlgHom Complex H (Module.End Complex V)),
  let J := fun w : G => w 3 = 3
  let t := g (Equiv.swap 0 3)
  let A := sumOver J (signed g)
  let B := sumOver J (fun w => g w)
  let eT := rc g T
  let eS := rc g S
  let eR := rc g R
  let outIndex : Fin 5 → Fin 24 := ![0, 0, 0, 1, 1]
  let inIndex : Fin 5 → Fin 24 := ![1, 2, 3, 1, 2]
  let entry := fun j : Fin 5 =>
    LinearMap.comp (Module.Basis.coord basis (outIndex j))
      (LinearMap.applyₗ (R := Complex) (basis (inIndex j)))
  let v : LinearMap (RingHom.id Complex) (Module.End Complex V) (Fin 5 → Complex) :=
    LinearMap.pi entry
  let weights : Fin 5 → Complex := ![-169, -209, -2, 32, 39]
  let ell : LinearMap (RingHom.id Complex) (Module.End Complex V) Complex :=
    Finset.sum Finset.univ (fun j => weights j • entry j)
  let L := fun k : Fin 24 =>
    ρ eT * LinearMap.mulLeft Complex (q (monomial k)) * ρ eR
  let target := eT * x 0 * eS * x 0 * eR
  let W := ρ target
  let table : Fin 4 → Fin 5 → Complex :=
    ![![1/4, -1/8, -1/16, 1/2, 0],
      ![-1/16, 0, -1/32, 1/8, -3/8],
      ![1/16, -1/8, 1/32, 1/8, -1/2],
      ![-3/16, 1/8, -1/32, -15/16, 5/8]]
  layout T ![(0, 0), (1, 0), (2, 0), (0, 1)] ∧
  layout S ![(0, 0), (0, 1), (1, 0), (1, 1)] ∧
  layout R ![(0, 0), (0, 1), (0, 2), (1, 0)] ∧
  cover dT dS ∧ cover dS dR ∧
  hook dT = 8 ∧ hook dS = 12 ∧ hook dR = 8 ∧
  (∀ i : Fin 3, g (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) ∧
  (∀ j : Fin 4, eval (z j) = x j) ∧
  eT = (8 : Complex)⁻¹ • ((1 + t) * A) ∧
  eS = (12 : Complex)⁻¹ •
    ((1 + g (Equiv.swap 0 1)) * (1 + g (Equiv.swap 2 3)) *
      (1 - g (Equiv.swap 0 2)) * (1 - g (Equiv.swap 1 3))) ∧
  eR = (8 : Complex)⁻¹ • (B * (1 - t)) ∧
  (∀ k : Fin 24, basis k = q (monomial k)) ∧
  (∀ (i : Fin 3) (f : P),
    (z (Fin.castSucc i) - z (Fin.succ i)) * dd i f = f - σ i f) ∧
  (∀ j : Fin 4, ρ (x j) = -LinearMap.mulLeft Complex (q (z j))) ∧
  (∀ (i : Fin 3) (f : P), ρ (s i) (q f) = q (σ i f + dd i f)) ∧
  (∀ k : Fin 24,
    let (a, b, c) := exponents k
    v (L k) = if a = 1 ∧ b = 2 then table c else 0) ∧
  (∀ k : Fin 24, ell (L k) = 0) ∧
  v W = ![1/8, -1/8, 0, 1/4, -1/4] ∧
  ell W = 13/4 ∧ ell W ≠ 0 ∧
  (∀ F : P, ell (ρ (eT * eval F * eR)) = 0 ∧ target ≠ eT * eval F * eR)
) := (
open RowColumnCertificate CoinvariantModel in
by
  classical
  dsimp only
  refine ⟨shapeT, shapeS, shapeR, ⟨T, standard_T⟩, ⟨S, standard_S⟩, ⟨R, standard_R⟩,
    g, poly, basis, divided, representation, ?_⟩
  dsimp only
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, coverTS, coverSR,
    hooks_T, hooks_S, hooks_R, g_p, DegenerateAffineHeckeAlgebra.polynomial_X Complex 4,
    ?_, rc_S, ?_, basis_apply, divided_spec, representation_dot, ?_, ?_, ell_L,
    v_target, ell_target, ?_, fun F => ⟨ell_polynomial F, target_ne F⟩⟩
  · change rc shapeT T = (8 : Complex)⁻¹ • ((1 + g t) *
      ∑ w ∈ @Finset.filter W (fun w => w 3 = 3) (Classical.decPred _) Finset.univ,
        permSign w • g w)
    rw [classical_parabolic]
    exact rc_T
  · change rc shapeR R = (8 : Complex)⁻¹ •
      ((∑ w ∈ @Finset.filter W (fun w => w 3 = 3) (Classical.decPred _) Finset.univ, g w) *
        (1 - g t))
    rw [classical_parabolic]
    exact rc_R
  · intro i f
    change representation (r i) (q f) = q (σ i f + divided i f)
    rw [representation_reflection, quotientTau_q]
    rfl
  · intro k
    change v (L k) = (let (a, b, c) := exponents k; if a = 1 ∧ b = 2 then table c else 0)
    rcases h : exponents k with ⟨a, b, c⟩
    simpa only [h] using v_L k
  · change ell targetOp ≠ 0
    rw [ell_target]
    norm_num
)

#print axioms RowColumnSeparatingCertificate
