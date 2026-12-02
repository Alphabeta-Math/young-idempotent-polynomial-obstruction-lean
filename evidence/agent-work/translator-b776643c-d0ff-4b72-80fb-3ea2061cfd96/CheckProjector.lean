import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.SetTheory.Cardinal.Finite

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
) := (
let Shape := fun n : Nat => { μ : YoungDiagram // YoungDiagram.card μ = n }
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
      fun _ _ => rfl)⟩⟩
)

noncomputable def SeminormalTableauProjector : (
∀ (n : Nat), 0 < n →
  ∀ (shape : { μ : YoungDiagram // YoungDiagram.card μ = n }),
    { t : StandardYoungTableau.1 n shape // StandardYoungTableau.2.1 n shape t } →
      MonoidAlgebra Complex (Equiv.Perm (Fin n))
) := (
let Cell := Nat × Nat
let GroupAlgebra := fun n : Nat => MonoidAlgebra Complex (Equiv.Perm (Fin n))
let content := fun cell : Cell => (Int.ofNat cell.2) - (Int.ofNat cell.1)
let addableContents := fun cells : Finset Cell =>
  let candidates :=
    insert (0, 0) (Finset.image (fun cell : Cell => (cell.1, Nat.succ cell.2)) cells ∪
      Finset.image (fun cell : Cell => (Nat.succ cell.1, cell.2)) cells)
  Finset.image content (Finset.filter (fun cell : Cell =>
    cell ∉ cells ∧
      (cell.1 = 0 ∨ (cell.1 - 1, cell.2) ∈ cells) ∧
      (cell.2 = 0 ∨ (cell.1, cell.2 - 1) ∈ cells)) candidates)
let projector : (k : Nat) → (Fin (k + 1) → Cell) → GroupAlgebra (k + 1) :=
  Nat.rec (motive := fun k => (Fin (k + 1) → Cell) → GroupAlgebra (k + 1))
    (fun _ => 1)
    (fun k previous cellAt =>
      let prefixCellAt := fun i : Fin (k + 1) => cellAt (Fin.castSucc i)
      let prefixShape := Finset.image prefixCellAt Finset.univ
      let lastLabel := Fin.last (k + 1)
      let lastContent := content (cellAt lastLabel)
      let otherContents := Finset.filter (fun c => c ≠ lastContent) (addableContents prefixShape)
      let jucysMurphy : GroupAlgebra (k + 2) :=
        Finset.sum Finset.univ (fun i : Fin (k + 1) =>
          MonoidAlgebra.single (Equiv.swap (Fin.castSucc i) lastLabel) (1 : Complex))
      let factor := fun c : Int =>
        ((Int.cast (lastContent - c) : Complex)⁻¹) •
          (jucysMurphy - algebraMap Complex (GroupAlgebra (k + 2)) (Int.cast c))
      let embed := Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := k + 1))
      MonoidAlgebra.mapDomainAlgHom Complex Complex embed (previous prefixCellAt) *
        List.prod (List.map factor (Finset.sort otherContents (fun a b => a ≤ b))))
fun n =>
  match n with
  | 0 => fun positive => False.elim (Nat.lt_irrefl 0 positive)
  | Nat.succ k => fun _ _ t =>
      projector k (fun i => Subtype.val (Equiv.symm (Subtype.val t) i))
)

example (shape : { μ : YoungDiagram // YoungDiagram.card μ = 1 })
    (t : { t : StandardYoungTableau.1 1 shape // StandardYoungTableau.2.1 1 shape t }) :
    SeminormalTableauProjector 1 (Nat.zero_lt_succ 0) shape t = 1 := rfl

#print axioms SeminormalTableauProjector
