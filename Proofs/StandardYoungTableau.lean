import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.SetTheory.Cardinal.Finite

set_option maxHeartbeats 2000000

-- Alphabeta Math, def-young-tableau-standard-tableau-and-shape, Definition,
-- lines 28–46 at 363e86f797eea4a7200d9ba311d75b4099d494e4.
-- With zero-based cell coordinates and label k represented by k - 1 in Fin n,
-- an equivalence gives the required bijection and preserves the adjacency tests
-- for standardness in the convention of §1 and the tableaux of (6).
-- The empty row list has no cells, and Fin 0 has no labels.
-- Both standardness conditions on the empty diagram are vacuous. Equiv.ext
-- gives uniqueness of the empty labeling and Subtype.ext gives uniqueness of
-- the empty standard tableau. YoungDiagram.ext recovers the shape from its
-- cells. The count field is the cardinality of the standard-tableau subtype.
--
-- The project's docs/literature-errors.md records that the symmetric-ideal
-- inference in “Some further observations” of MathOverflow 469530 fails.
-- The three-strand PBW leading term of e_T x_1 e_S survives multiplication by
-- x_1 + x_2 + x_3, as recorded in symmetric-ideal-leading-certificate.json.
-- The question’s two-dot examples vanish on both sides by the
-- sign/trivial degree bound. The Vandermonde display on p. 1 of Lascoux,
-- arXiv:1011.5815v1, includes zero diagonal factors and requires i < j.
-- The construction below uses only the portal's tableau definition.

noncomputable def StandardYoungTableau : (
let Shape := fun n : Nat => { μ : YoungDiagram // YoungDiagram.card μ = n }
let emptyShape : Shape 0 := ⟨YoungDiagram.ofRowLens [] List.sortedGE_nil, rfl⟩
Σ tableau : ((n : Nat) → Shape n → Type),
Σ isStandard : ((n : Nat) → (shape : Shape n) → tableau n shape → Prop),
let Std := fun (n : Nat) (shape : Shape n) => { t : tableau n shape // isStandard n shape t }
Σ empty : Std 0 emptyShape,
Σ count : ((n : Nat) → Shape n → Nat),
  PLift (
    (∀ t : tableau 0 emptyShape, t = Subtype.val empty) ∧
    (∀ t : Std 0 emptyShape, t = empty) ∧
    (∀ μ ν : YoungDiagram, YoungDiagram.cells μ = YoungDiagram.cells ν → μ = ν) ∧
    (∀ (n : Nat) (shape : Shape n), count n shape = Nat.card (Std n shape)))
) :=
(let Shape := fun n : Nat => { μ : YoungDiagram // YoungDiagram.card μ = n }
let emptyShape : Shape 0 := ⟨YoungDiagram.ofRowLens [] List.sortedGE_nil, rfl⟩
let Tableau := fun (n : Nat) (shape : Shape n) =>
  { cell : Nat × Nat // cell ∈ YoungDiagram.cells (Subtype.val shape) } ≃ Fin n
let IsStandard := fun (n : Nat) (shape : Shape n) (t : Tableau n shape) =>
  (∀ (i j : Nat) (h : (i, j) ∈ YoungDiagram.cells (Subtype.val shape))
      (hr : (i, Nat.succ j) ∈ YoungDiagram.cells (Subtype.val shape)),
    t ⟨(i, j), h⟩ < t ⟨(i, Nat.succ j), hr⟩) ∧
  (∀ (i j : Nat) (h : (i, j) ∈ YoungDiagram.cells (Subtype.val shape))
      (hc : (Nat.succ i, j) ∈ YoungDiagram.cells (Subtype.val shape)),
    t ⟨(i, j), h⟩ < t ⟨(Nat.succ i, j), hc⟩)
let Std := fun (n : Nat) (shape : Shape n) => { t : Tableau n shape // IsStandard n shape t }
let noCell : ∀ cell : Nat × Nat, cell ∈ YoungDiagram.cells (Subtype.val emptyShape) → False :=
  fun cell h => Finset.notMem_empty cell h
let emptyMap : Tableau 0 emptyShape :=
  { toFun := fun cell => False.elim (noCell (Subtype.val cell) (Subtype.property cell))
    invFun := Fin.elim0
    left_inv := fun cell => False.elim (noCell (Subtype.val cell) (Subtype.property cell))
    right_inv := fun label => Fin.elim0 label }
let empty : Std 0 emptyShape :=
  ⟨emptyMap, show IsStandard 0 emptyShape emptyMap from
    ⟨fun i j h _ => False.elim (noCell (i, j) h),
      fun i j h _ => False.elim (noCell (i, j) h)⟩⟩
let uniqueEmpty : ∀ t : Tableau 0 emptyShape, t = Subtype.val empty :=
  fun _ => Equiv.ext fun cell => False.elim (noCell (Subtype.val cell) (Subtype.property cell))
let count := fun (n : Nat) (shape : Shape n) => Nat.card (Std n shape)
⟨Tableau, IsStandard, empty, count,
  PLift.up ⟨
    (show ∀ t : Tableau 0 emptyShape, t = Subtype.val empty from uniqueEmpty),
    (show ∀ t : Std 0 emptyShape, t = empty from
      fun t => Subtype.ext (uniqueEmpty (Subtype.val t))),
    (show ∀ μ ν : YoungDiagram, YoungDiagram.cells μ = YoungDiagram.cells ν → μ = ν from
      fun _ _ h => YoungDiagram.ext h),
    (show ∀ (n : Nat) (shape : Shape n), count n shape = Nat.card (Std n shape) from
      fun _ _ => rfl)⟩⟩)
