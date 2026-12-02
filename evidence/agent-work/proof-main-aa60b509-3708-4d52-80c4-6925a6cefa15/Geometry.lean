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
    exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide : rowPrefix shapeT 2 ≠ rowPrefix shapeS 2) e) (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide), ?_⟩
  rintro ⟨f, hTf, hfS⟩
  rcases classifyShapes f with rfl | rfl | rfl | rfl | rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide : ¬ rowPrefix shapeT 1 ≤ rowPrefix shapeBottom 1) (hTf.2 1)
  · exact hTf.1 rfl
  · exact hfS.1 rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide : ¬ rowPrefix shapeR 1 ≤ rowPrefix shapeS 1) (hfS.2 1)
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide : ¬ rowPrefix shapeTop 1 ≤ rowPrefix shapeS 1) (hfS.2 1)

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
    exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide : rowPrefix shapeS 1 ≠ rowPrefix shapeR 1) e) (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide), ?_⟩
  rintro ⟨f, hSf, hfR⟩
  rcases classifyShapes f with rfl | rfl | rfl | rfl | rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide : ¬ rowPrefix shapeS 1 ≤ rowPrefix shapeBottom 1) (hSf.2 1)
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide : ¬ rowPrefix shapeS 2 ≤ rowPrefix shapeT 2) (hSf.2 2)
  · exact hSf.1 rfl
  · exact hfR.1 rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT, shapeS, shapeR, shapeTop]; decide : ¬ rowPrefix shapeTop 1 ≤ rowPrefix shapeR 1) (hfR.2 1)

end
end RowColumnCertificate
