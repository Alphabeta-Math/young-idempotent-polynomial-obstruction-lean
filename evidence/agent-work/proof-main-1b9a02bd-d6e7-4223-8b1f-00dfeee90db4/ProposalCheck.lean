import Mathlib.Algebra.Group.Subgroup.Lattice
import Proofs.StandardYoungTableau

set_option maxHeartbeats 2000000

-- Alphabeta Math, “Row and column stabilizers of a tableau”, Definition,
-- lines 28–52 at 363e86f797eea4a7200d9ba311d75b4099d494e4.
-- The checked StandardYoungTableau.1 supplies the bijection from diagram
-- cells to labels. Row and column sets are implemented as fibers of the
-- coordinates of the inverse labeling, so the indexed partitions follow
-- directly. The range proofs recover the displayed formulas using the
-- diagram's row and column lengths. The cell in column zero or row zero
-- gives nonemptiness for each indexed row or column, respectively.
-- Preserving a coordinate is closed under composition and inversion.
-- Bijectivity identifies this condition with preserving each individual
-- set onto itself, and postcomposition gives the source's left action.
-- This identifies the subgroups in (3) of the manuscript, used at
-- Theorem 1, step 1, to obtain the row and signed column sums in (7).
-- At n = 0, Fin 0 and the cell type are empty, so the labeling and
-- permutation are unique and both subgroups are the full trivial group.
--
-- MathOverflow 469530, “Some further observations”, infers reduction
-- modulo the positive-degree symmetric ideal. Manuscript §4 gives
-- (x₁ - 2*x₂ + x₃)/18 as the identity coefficient in the leading PBW
-- symbol of the three-strand column–hook sandwich with x₁. Multiplying
-- by x₁ + x₂ + x₃ leaves it nonzero, so the manuscript uses central
-- coefficients or an actual central specialization. Its §4 also verifies
-- that the displayed three-strand examples vanish on both sides by degree.
-- Lascoux, arXiv:1011.5815v1, p. 1, prints i ≤ j in the Vandermonde
-- product, which introduces diagonal zero factors. The intended range is
-- i < j. The stabilizer construction uses the portal set formulas.

noncomputable def TableauRowColumnStabilizers : (
∀ (n : Nat) (shape : { μ : YoungDiagram // YoungDiagram.card μ = n })
  (t : StandardYoungTableau.1 n shape),
  let d := Subtype.val shape
  let Cell := { c : Nat × Nat // c ∈ YoungDiagram.cells d }
  let e : Cell ≃ Fin n := t
  let rowCell := fun (i : Fin (YoungDiagram.colLen d 0)) (j : Fin (YoungDiagram.rowLen d (Fin.val i))) =>
    (⟨(Fin.val i, Fin.val j), (YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_rowLen.2 (Fin.isLt j))⟩ : Cell)
  let colCell := fun (j : Fin (YoungDiagram.rowLen d 0)) (i : Fin (YoungDiagram.colLen d (Fin.val j))) =>
    (⟨(Fin.val i, Fin.val j), (YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_colLen.2 (Fin.isLt i))⟩ : Cell)
  let rowIndex := fun (c : Cell) =>
    (⟨Prod.fst (Subtype.val c), YoungDiagram.mem_iff_lt_colLen.1
      (YoungDiagram.up_left_mem d (Nat.le_refl _) (Nat.zero_le _)
        ((YoungDiagram.mem_cells _).1 (Subtype.property c)))⟩ : Fin (YoungDiagram.colLen d 0))
  let colIndex := fun (c : Cell) =>
    (⟨Prod.snd (Subtype.val c), YoungDiagram.mem_iff_lt_rowLen.1
      (YoungDiagram.up_left_mem d (Nat.zero_le _) (Nat.le_refl _)
        ((YoungDiagram.mem_cells _).1 (Subtype.property c)))⟩ : Fin (YoungDiagram.rowLen d 0))
  Σ A : Fin (YoungDiagram.colLen d 0) → Set (Fin n),
  Σ B : Fin (YoungDiagram.rowLen d 0) → Set (Fin n),
  Σ R : Subgroup (Equiv.Perm (Fin n)),
  Σ C : Subgroup (Equiv.Perm (Fin n)),
  Σ action : MulAction (Equiv.Perm (Fin n)) (Cell ≃ Fin n),
  let relabel : Equiv.Perm (Fin n) → (Cell ≃ Fin n) :=
    fun σ =>
      letI : MulAction (Equiv.Perm (Fin n)) (Cell ≃ Fin n) := action
      SMul.smul σ e
  PLift (
    (n = 0 →
      YoungDiagram.colLen d 0 = 0 ∧ YoungDiagram.rowLen d 0 = 0 ∧
      (∀ t' : StandardYoungTableau.1 n shape, t' = t) ∧
      R = ⊤ ∧ C = ⊤ ∧ (∀ σ : Equiv.Perm (Fin n), σ = 1)) ∧
    (1 ≤ n →
      0 < YoungDiagram.colLen d 0 ∧ 0 < YoungDiagram.rowLen d 0 ∧
      (∀ i, A i = Set.range (fun j => e (rowCell i j))) ∧
      (∀ j, B j = Set.range (fun i => e (colCell j i))) ∧
      (∀ i i', i ≠ i' → Disjoint (A i) (A i')) ∧
      (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧
      (∀ a, ∃ i, a ∈ A i) ∧ (∀ a, ∃ j, a ∈ B j) ∧
      (∀ i, Set.Nonempty (A i)) ∧ (∀ j, Set.Nonempty (B j))) ∧
    (∀ σ : Equiv.Perm (Fin n),
      σ ∈ R ↔ ∀ i, Set.image (fun a => σ a) (A i) = A i) ∧
    (∀ σ : Equiv.Perm (Fin n),
      σ ∈ C ↔ ∀ j, Set.image (fun a => σ a) (B j) = B j) ∧
    (∀ (σ : Equiv.Perm (Fin n)) (c : Cell), (relabel σ) c = σ (e c)) ∧
    (∀ σ : Equiv.Perm (Fin n),
      σ ∈ R ↔ ∀ c : Cell, rowIndex (Equiv.symm e ((relabel σ) c)) = rowIndex c) ∧
    (∀ σ : Equiv.Perm (Fin n),
      σ ∈ C ↔ ∀ c : Cell, colIndex (Equiv.symm e ((relabel σ) c)) = colIndex c))
) :=
(fun n shape t =>
  let d := Subtype.val shape
  let Cell := { c : Nat × Nat // c ∈ YoungDiagram.cells d }
  let e : Cell ≃ Fin n := t
  let rowCell := fun (i : Fin (YoungDiagram.colLen d 0)) (j : Fin (YoungDiagram.rowLen d (Fin.val i))) =>
    (⟨(Fin.val i, Fin.val j), (YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_rowLen.2 (Fin.isLt j))⟩ : Cell)
  let colCell := fun (j : Fin (YoungDiagram.rowLen d 0)) (i : Fin (YoungDiagram.colLen d (Fin.val j))) =>
    (⟨(Fin.val i, Fin.val j), (YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_colLen.2 (Fin.isLt i))⟩ : Cell)
  let rowIndex := fun (c : Cell) =>
    (⟨Prod.fst (Subtype.val c), YoungDiagram.mem_iff_lt_colLen.1
      (YoungDiagram.up_left_mem d (Nat.le_refl _) (Nat.zero_le _)
        ((YoungDiagram.mem_cells _).1 (Subtype.property c)))⟩ : Fin (YoungDiagram.colLen d 0))
  let colIndex := fun (c : Cell) =>
    (⟨Prod.snd (Subtype.val c), YoungDiagram.mem_iff_lt_rowLen.1
      (YoungDiagram.up_left_mem d (Nat.zero_le _) (Nat.le_refl _)
        ((YoungDiagram.mem_cells _).1 (Subtype.property c)))⟩ : Fin (YoungDiagram.rowLen d 0))
  let fiber := fun {ι : Type} (f : Fin n → ι) (i : ι) => ({ a | f a = i } : Set (Fin n))
  let stabilizer := fun {ι : Type} (f : Fin n → ι) =>
    ({ carrier := { σ | ∀ a, f (σ a) = f a }
       one_mem' := fun _ => rfl
       mul_mem' := fun {σ τ} hσ hτ a => Eq.trans (hσ (τ a)) (hτ a)
       inv_mem' := fun {σ} hσ a =>
         Eq.trans (Eq.symm (hσ (Equiv.symm σ a))) (congrArg f (Equiv.apply_symm_apply σ a)) } :
      Subgroup (Equiv.Perm (Fin n)))
  let rowOf := fun a : Fin n => rowIndex (Equiv.symm e a)
  let colOf := fun a : Fin n => colIndex (Equiv.symm e a)
  let A := fiber rowOf
  let B := fiber colOf
  let R := stabilizer rowOf
  let C := stabilizer colOf
  let action : MulAction (Equiv.Perm (Fin n)) (Cell ≃ Fin n) :=
    { smul := fun σ u => Equiv.trans u σ
      one_smul := fun u => Equiv.ext fun _ => rfl
      mul_smul := fun σ τ u => Equiv.ext fun _ => rfl }
  let relabel : Equiv.Perm (Fin n) → (Cell ≃ Fin n) :=
    fun σ =>
      letI : MulAction (Equiv.Perm (Fin n)) (Cell ≃ Fin n) := action
      SMul.smul σ e
  have fiberDisjoint {ι : Type} (f : Fin n → ι) (i j : ι) (h : i ≠ j) :
      Disjoint (fiber f i) (fiber f j) :=
    Set.disjoint_left.2 (fun _ hi hj => h (Eq.trans (Eq.symm hi) hj))
  have preservesImages {ι : Type} (f : Fin n → ι) (σ : Equiv.Perm (Fin n)) :
      σ ∈ stabilizer f ↔ ∀ i, Set.image (fun a => σ a) (fiber f i) = fiber f i := by
    change (∀ a, f (σ a) = f a) ↔ _
    constructor
    · intro h i
      apply Set.Subset.antisymm
      · rintro _ ⟨a, ha, rfl⟩
        exact Eq.trans (h a) ha
      · intro a ha
        refine ⟨Equiv.symm σ a, ?_, Equiv.apply_symm_apply σ a⟩
        exact Eq.trans (Eq.symm (h (Equiv.symm σ a)))
          (Eq.trans (congrArg f (Equiv.apply_symm_apply σ a)) ha)
    · intro h a
      have ha : σ a ∈ Set.image (fun b => σ b) (fiber f (f a)) :=
        Set.mem_image_of_mem _ rfl
      rw [h (f a)] at ha
      exact ha
  have stabilizerRelabel {ι : Type} (coord : Cell → ι) (σ : Equiv.Perm (Fin n)) :
      σ ∈ stabilizer (fun a => coord (Equiv.symm e a)) ↔
        ∀ c : Cell, coord (Equiv.symm e ((relabel σ) c)) = coord c := by
    change (∀ a, coord (Equiv.symm e (σ a)) = coord (Equiv.symm e a)) ↔
      (∀ c : Cell, coord (Equiv.symm e (σ (e c))) = coord c)
    constructor
    · intro h c
      simpa only [Equiv.symm_apply_apply] using h (e c)
    · intro h a
      simpa only [Equiv.apply_symm_apply] using h (Equiv.symm e a)
  have rowFormula (i : Fin (YoungDiagram.colLen d 0)) :
      A i = Set.range (fun j => e (rowCell i j)) := by
    apply Set.ext
    intro a
    change rowIndex (Equiv.symm e a) = i ↔ ∃ j, e (rowCell i j) = a
    constructor
    · intro ha
      let c := Equiv.symm e a
      have hi : Prod.fst (Subtype.val c) = Fin.val i := congrArg Fin.val ha
      have hj : Prod.snd (Subtype.val c) < YoungDiagram.rowLen d (Fin.val i) := by
        rw [← hi]
        exact YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 (Subtype.property c))
      let j : Fin (YoungDiagram.rowLen d (Fin.val i)) := ⟨Prod.snd (Subtype.val c), hj⟩
      have hc : rowCell i j = c := Subtype.ext (Prod.ext (Eq.symm hi) rfl)
      exact ⟨j, Eq.trans (congrArg (fun x => e x) hc) (Equiv.apply_symm_apply e a)⟩
    · rintro ⟨j, rfl⟩
      rw [Equiv.symm_apply_apply]
  have colFormula (j : Fin (YoungDiagram.rowLen d 0)) :
      B j = Set.range (fun i => e (colCell j i)) := by
    apply Set.ext
    intro a
    change colIndex (Equiv.symm e a) = j ↔ ∃ i, e (colCell j i) = a
    constructor
    · intro ha
      let c := Equiv.symm e a
      have hj : Prod.snd (Subtype.val c) = Fin.val j := congrArg Fin.val ha
      have hi : Prod.fst (Subtype.val c) < YoungDiagram.colLen d (Fin.val j) := by
        rw [← hj]
        exact YoungDiagram.mem_iff_lt_colLen.1 ((YoungDiagram.mem_cells _).1 (Subtype.property c))
      let i : Fin (YoungDiagram.colLen d (Fin.val j)) := ⟨Prod.fst (Subtype.val c), hi⟩
      have hc : colCell j i = c := Subtype.ext (Prod.ext rfl (Eq.symm hj))
      exact ⟨i, Eq.trans (congrArg (fun x => e x) hc) (Equiv.apply_symm_apply e a)⟩
    · rintro ⟨i, rfl⟩
      rw [Equiv.symm_apply_apply]
  have rowNonempty (i : Fin (YoungDiagram.colLen d 0)) : Set.Nonempty (A i) := by
    let c : Cell := ⟨(Fin.val i, 0), (YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_colLen.2 (Fin.isLt i))⟩
    refine ⟨e c, ?_⟩
    change rowIndex (Equiv.symm e (e c)) = i
    rw [Equiv.symm_apply_apply]
  have colNonempty (j : Fin (YoungDiagram.rowLen d 0)) : Set.Nonempty (B j) := by
    let c : Cell := ⟨(0, Fin.val j), (YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_rowLen.2 (Fin.isLt j))⟩
    refine ⟨e c, ?_⟩
    change colIndex (Equiv.symm e (e c)) = j
    rw [Equiv.symm_apply_apply]
  ⟨A, B, R, C, action, PLift.up ⟨
    (show n = 0 →
      YoungDiagram.colLen d 0 = 0 ∧ YoungDiagram.rowLen d 0 = 0 ∧
      (∀ t' : StandardYoungTableau.1 n shape, t' = t) ∧
      R = ⊤ ∧ C = ⊤ ∧ (∀ σ : Equiv.Perm (Fin n), σ = 1) from by
      intro hn
      have noLabel (a : Fin n) : False := Fin.elim0 (Fin.cast hn a)
      have noCell (c : Cell) : False := noLabel (e c)
      have noRows : YoungDiagram.colLen d 0 = 0 :=
        Nat.eq_zero_of_not_pos fun h => noCell
          ⟨(0, 0), (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_colLen.2 h)⟩
      have noCols : YoungDiagram.rowLen d 0 = 0 :=
        Nat.eq_zero_of_not_pos fun h => noCell
          ⟨(0, 0), (YoungDiagram.mem_cells _).2 (YoungDiagram.mem_iff_lt_rowLen.2 h)⟩
      exact ⟨noRows, noCols,
        fun _ => Equiv.ext fun c => False.elim (noCell c),
        (Subgroup.eq_top_iff' R).2 (fun _ a => False.elim (noLabel a)),
        (Subgroup.eq_top_iff' C).2 (fun _ a => False.elim (noLabel a)),
        fun _ => Equiv.ext fun a => False.elim (noLabel a)⟩),
    (show 1 ≤ n →
      0 < YoungDiagram.colLen d 0 ∧ 0 < YoungDiagram.rowLen d 0 ∧
      (∀ i, A i = Set.range (fun j => e (rowCell i j))) ∧
      (∀ j, B j = Set.range (fun i => e (colCell j i))) ∧
      (∀ i i', i ≠ i' → Disjoint (A i) (A i')) ∧
      (∀ j j', j ≠ j' → Disjoint (B j) (B j')) ∧
      (∀ a, ∃ i, a ∈ A i) ∧ (∀ a, ∃ j, a ∈ B j) ∧
      (∀ i, Set.Nonempty (A i)) ∧ (∀ j, Set.Nonempty (B j)) from by
      intro hn
      let c := Equiv.symm e ⟨0, hn⟩
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.isLt (rowIndex c)),
        Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.isLt (colIndex c)),
        rowFormula, colFormula, fiberDisjoint rowOf, fiberDisjoint colOf,
        fun a => ⟨rowOf a, rfl⟩, fun a => ⟨colOf a, rfl⟩, rowNonempty, colNonempty⟩),
    (show ∀ σ : Equiv.Perm (Fin n),
      σ ∈ R ↔ ∀ i, Set.image (fun a => σ a) (A i) = A i from preservesImages rowOf),
    (show ∀ σ : Equiv.Perm (Fin n),
      σ ∈ C ↔ ∀ j, Set.image (fun a => σ a) (B j) = B j from preservesImages colOf),
    (show ∀ (σ : Equiv.Perm (Fin n)) (c : Cell), (relabel σ) c = σ (e c) from fun _ _ => rfl),
    (show ∀ σ : Equiv.Perm (Fin n),
      σ ∈ R ↔ ∀ c : Cell, rowIndex (Equiv.symm e ((relabel σ) c)) = rowIndex c from stabilizerRelabel rowIndex),
    (show ∀ σ : Equiv.Perm (Fin n),
      σ ∈ C ↔ ∀ c : Cell, colIndex (Equiv.symm e ((relabel σ) c)) = colIndex c from stabilizerRelabel colIndex)⟩⟩)

#print axioms TableauRowColumnStabilizers
