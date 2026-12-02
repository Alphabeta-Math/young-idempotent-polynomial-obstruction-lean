import StatementCandidate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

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
