import Common

namespace SymIdealProof

open BigOperators
noncomputable section

def column : Shape 3 := ⟨YoungDiagram.ofRowLens [1, 1, 1] (by decide), by decide⟩
def hook : Shape 3 := ⟨YoungDiagram.ofRowLens [2, 1] (by decide), by decide⟩
def row : Shape 3 := ⟨YoungDiagram.ofRowLens [3] (by decide), by decide⟩

def columnCells : Fin 3 → Nat × Nat := ![(0, 0), (1, 0), (2, 0)]
def hookCells : Fin 3 → Nat × Nat := ![(0, 0), (0, 1), (1, 0)]
def rowCells : Fin 3 → Nat × Nat := ![(0, 0), (0, 1), (0, 2)]

def mkTableau (d : Shape 3) (cells : Fin 3 → Nat × Nat)
    (hm : ∀ i, cells i ∈ d.val.cells) (hi : Function.Injective cells) : Tab 3 d :=
  (Equiv.ofBijective (fun i => (⟨cells i, hm i⟩ : {c // c ∈ d.val.cells}))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => hi (congrArg Subtype.val h), by
        rw [Fintype.card_fin, Fintype.card_coe]
        exact d.2.symm⟩)).symm

theorem mkTableau_cellAt (d : Shape 3) (cells : Fin 3 → Nat × Nat)
    (hm : ∀ i, cells i ∈ d.val.cells) (hi : Function.Injective cells) :
    cellAt (mkTableau d cells hm hi) = cells := rfl

theorem standard_of_cellAt {d : Shape 3} {T : Tab 3 d} {cells : Fin 3 → Nat × Nat}
    (h : cellAt T = cells)
    (hr : ∀ a b : Fin 3, (cells a).1 = (cells b).1 → (cells a).2 + 1 = (cells b).2 → a < b)
    (hc : ∀ a b : Fin 3, (cells a).2 = (cells b).2 → (cells a).1 + 1 = (cells b).1 → a < b) :
    StandardYoungTableau.2.1 3 d T := by
  let E : {c // c ∈ d.val.cells} ≃ Fin 3 := T
  have he (c : {c // c ∈ d.val.cells}) : cells (E c) = c.val := by
    rw [← h]
    change (E.symm (E c)).val = c.val
    rw [E.symm_apply_apply]
  constructor
  · intro i j h1 h2
    exact hr (E ⟨(i, j), h1⟩) (E ⟨(i, j + 1), h2⟩)
      (by rw [he, he]) (by rw [he, he])
  · intro i j h1 h2
    exact hc (E ⟨(i, j), h1⟩) (E ⟨(i + 1, j), h2⟩)
      (by rw [he, he]) (by rw [he, he])

def columnT : Tab 3 column :=
  mkTableau column columnCells (by decide) (by
    exact (show ∀ i j : Fin 3, columnCells i = columnCells j → i = j by decide))

def hookT : Tab 3 hook :=
  mkTableau hook hookCells (by decide) (by
    exact (show ∀ i j : Fin 3, hookCells i = hookCells j → i = j by decide))

def rowT : Tab 3 row :=
  mkTableau row rowCells (by decide) (by
    exact (show ∀ i j : Fin 3, rowCells i = rowCells j → i = j by decide))

theorem column_standard : StandardYoungTableau.2.1 3 column columnT :=
  standard_of_cellAt (show cellAt columnT = columnCells from rfl) (by decide) (by decide)

theorem hook_standard : StandardYoungTableau.2.1 3 hook hookT :=
  standard_of_cellAt (show cellAt hookT = hookCells from rfl) (by decide) (by decide)

theorem row_standard : StandardYoungTableau.2.1 3 row rowT :=
  standard_of_cellAt (show cellAt rowT = rowCells from rfl) (by decide) (by decide)

@[simp] theorem column_rowLens : column.val.rowLens = [1, 1, 1] :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := by decide) (by decide)

@[simp] theorem hook_rowLens : hook.val.rowLens = [2, 1] :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := by decide) (by decide)

@[simp] theorem row_rowLens : row.val.rowLens = [3] :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := by decide) (by decide)

theorem rowLen_getElem {n : Nat} (d : Shape n) (i : Nat) :
    d.val.rowLen i = d.val.rowLens[i]?.getD 0 := by
  by_cases hi : i < d.val.rowLens.length
  · rw [List.getElem?_eq_getElem hi]
    exact (YoungDiagram.get_rowLens (h := hi)).symm
  · rw [List.getElem?_eq_none (by omega)]
    exact (DominanceOnPartitions n).2.2.2.2.2.1 d i (by omega)

theorem column_ne_hook : column ≠ hook := by
  intro h
  have h' := congrArg (fun d : Shape 3 => d.val.rowLens) h
  simp at h'

theorem hook_ne_row : hook ≠ row := by
  intro h
  have h' := congrArg (fun d : Shape 3 => d.val.rowLens) h
  simp at h'

theorem shape3_cases (d : Shape 3) : d = column ∨ d = hook ∨ d = row := by
  have hs : d.val.rowLens.sum = 3 := d.val.sum_rowLens_eq_card.trans d.2
  have hp := d.val.pos_of_mem_rowLens
  have hd := d.val.rowLens_sorted
  have hl : d.val.rowLens = [1, 1, 1] ∨ d.val.rowLens = [2, 1] ∨ d.val.rowLens = [3] := by
    generalize d.val.rowLens = l at hs hp hd ⊢
    rcases l with _ | ⟨a, l⟩
    · simp at hs
    have ha := hp a (by simp)
    rcases l with _ | ⟨b, l⟩
    · simp at hs
      simp [hs]
    have hb := hp b (by simp)
    have hab : b ≤ a := hd (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) (by exact Nat.zero_le 1)
    rcases l with _ | ⟨c, l⟩
    · simp at hs
      have h₁ : a = 2 := by omega
      have h₂ : b = 1 := by omega
      simp [h₁, h₂]
    have hc := hp c (by simp)
    rcases l with _ | ⟨z, l⟩
    · simp at hs
      have h₁ : a = 1 := by omega
      have h₂ : b = 1 := by omega
      have h₃ : c = 1 := by omega
      simp [h₁, h₂, h₃]
    have hz := hp z (by simp)
    simp only [List.sum_cons] at hs
    omega
  have hinj : Function.Injective YoungDiagram.rowLens :=
    fun x y h => YoungDiagram.equivListRowLens.injective (Subtype.ext h)
  rcases hl with h | h | h
  · exact Or.inl (Subtype.ext (hinj (h.trans column_rowLens.symm)))
  · exact Or.inr (Or.inl (Subtype.ext (hinj (h.trans hook_rowLens.symm))))
  · exact Or.inr (Or.inr (Subtype.ext (hinj (h.trans row_rowLens.symm))))

theorem prefix_saturates (d : Shape 3) (k : Nat) (hk : 3 ≤ k) : rowPrefix d k = 3 := by
  have hd : d.val.rowLens.length ≤ 3 := by
    rcases shape3_cases d with rfl | rfl | rfl <;> simp
  exact (DominanceOnPartitions 3).2.2.2.2.2.2 d k (hd.trans hk)

theorem column_hook_strict : strict column hook := by
  constructor
  · exact column_ne_hook
  · intro k
    by_cases hk : k < 3
    · have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases h with rfl | rfl | rfl <;> simp [rowPrefix, Finset.sum_range_succ, rowLen_getElem]
    · rw [prefix_saturates column k (by omega), prefix_saturates hook k (by omega)]

theorem hook_row_strict : strict hook row := by
  constructor
  · exact hook_ne_row
  · intro k
    by_cases hk : k < 3
    · have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases h with rfl | rfl | rfl <;> simp [rowPrefix, Finset.sum_range_succ, rowLen_getElem]
    · rw [prefix_saturates hook k (by omega), prefix_saturates row k (by omega)]

theorem column_hook_cover : cover column hook := by
  refine ⟨column_hook_strict, ?_⟩
  rintro ⟨d, h1, h2⟩
  rcases shape3_cases d with rfl | rfl | rfl
  · exact h1.1 rfl
  · exact h2.1 rfl
  · exact (show ¬ rowPrefix row 1 ≤ rowPrefix hook 1 by simp [rowPrefix, rowLen_getElem]) (h2.2 1)

theorem hook_row_cover : cover hook row := by
  refine ⟨hook_row_strict, ?_⟩
  rintro ⟨d, h1, h2⟩
  rcases shape3_cases d with rfl | rfl | rfl
  · exact (show ¬ rowPrefix hook 1 ≤ rowPrefix column 1 by simp [rowPrefix, rowLen_getElem]) (h1.2 1)
  · exact h1.1 rfl
  · exact h2.1 rfl

end
end SymIdealProof
