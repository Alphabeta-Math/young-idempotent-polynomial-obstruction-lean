import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable def StandardYoungTableau : (let Shape := fun n : Nat => { μ : YoungDiagram // YoungDiagram.card μ = n }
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
    (∀ (n : Nat) (shape : Shape n), count n shape = Nat.card (Std n shape)))) := (let Shape := fun n : Nat => { μ : YoungDiagram // YoungDiagram.card μ = n }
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

noncomputable def SeminormalTableauProjector : (∀ (n : Nat), 0 < n →
  ∀ (shape : { μ : YoungDiagram // YoungDiagram.card μ = n }),
    { t : StandardYoungTableau.1 n shape // StandardYoungTableau.2.1 n shape t } →
      MonoidAlgebra Complex (Equiv.Perm (Fin n))) := (let Cell := Nat × Nat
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
      projector k (fun i => Subtype.val (Equiv.symm (Subtype.val t) i)))

noncomputable def DegenerateAffineHeckeAlgebra : (∀ d : Nat,
  let G := Sum (Fin d) (Fin (d - 1))
  let F := FreeAlgebra Complex G
  Sigma fun I : TwoSidedIdeal F =>
    Prod (AlgHom Complex F (RingCon.Quotient (TwoSidedIdeal.ringCon I)))
      (Prod (Module.Basis (FreeMonoid G) Complex F)
        (∀ (A : Type*) [Semiring A] [Algebra Complex A] (f : G → A),
          Unique { φ : AlgHom Complex F A //
            ∀ g : G, φ (FreeAlgebra.ι Complex g) = f g }))) := (fun d =>
  let G := Sum (Fin d) (Fin (d - 1))
  let F := FreeAlgebra Complex G
  let x : Fin d → F := fun i => FreeAlgebra.ι Complex (Sum.inl i : G)
  let s : Fin (d - 1) → F := fun i => FreeAlgebra.ι Complex (Sum.inr i : G)
  let lo : Fin (d - 1) → Fin d :=
    fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩
  let hi : Fin (d - 1) → Fin d :=
    fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  let relators : Set F :=
    {r |
      (∃ i j : Fin d, r = x i * x j - x j * x i) ∨
      (∃ i : Fin (d - 1), r = s i ^ 2 - 1) ∨
      (∃ i j : Fin (d - 1), j.val = i.val + 1 ∧
        r = s i * s j * s i - s j * s i * s j) ∨
      (∃ i j : Fin (d - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
        r = s i * s j - s j * s i) ∨
      (∃ (i : Fin (d - 1)) (j : Fin d), j ≠ lo i ∧ j ≠ hi i ∧
        r = s i * x j - x j * s i) ∨
      (∃ i : Fin (d - 1), r = s i * x (hi i) - x (lo i) * s i - 1) ∨
      (∃ i : Fin (d - 1), r = x (hi i) * s i - s i * x (lo i) - 1)}
  let I := TwoSidedIdeal.span relators
  ⟨I, RingCon.mkₐ Complex (TwoSidedIdeal.ringCon I),
    FreeAlgebra.basisFreeMonoid Complex G,
    fun _ _ _ f =>
      { default := ⟨FreeAlgebra.lift Complex f, FreeAlgebra.lift_ι_apply f⟩
        uniq := fun φ => Subtype.ext
          ((FreeAlgebra.lift_unique f φ.val).mp (funext φ.property)) }⟩)

noncomputable def SeminormalSeparatingCertificate : Prop :=
  let P := MvPolynomial (Fin 4) Complex
  let z : Fin 4 → P := MvPolynomial.X
  let I : Ideal P :=
    Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.esymm (Fin 4) Complex (j.val + 1)))
  let V := HasQuotient.Quotient P I
  let q : AlgHom Complex P V := Ideal.Quotient.mkₐ Complex I
  let Z : Fin 4 → Module.End Complex V := fun j => LinearMap.mulLeft Complex (q (z j))
  let exponents : Fin 24 ≃ (Fin 2 × Fin 3 × Fin 4) :=
    Equiv.trans (Equiv.symm (finProdFinEquiv : (Fin 2 × Fin 12) ≃ Fin 24))
      (Equiv.prodCongr (Equiv.refl (Fin 2))
        (Equiv.symm (finProdFinEquiv : (Fin 3 × Fin 4) ≃ Fin 12)))
  let D := DegenerateAffineHeckeAlgebra.{0} 4
  let H := RingCon.Quotient (TwoSidedIdeal.ringCon D.1)
  let x : Fin 4 → H :=
    fun j => D.2.1 (FreeAlgebra.ι Complex (Sum.inl j : Sum (Fin 4) (Fin 3)))
  let s : Fin 3 → H :=
    fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
  let σ : Fin 3 → AlgHom Complex P P :=
    fun i => MvPolynomial.rename (Equiv.swap (Fin.castSucc i) (Fin.succ i))
  let G := Equiv.Perm (Fin 4)
  let K := MonoidAlgebra Complex G
  let Shape := {d : YoungDiagram // YoungDiagram.card d = 4}
  let Std := fun d : Shape =>
    {t : StandardYoungTableau.1 4 d // StandardYoungTableau.2.1 4 d t}
  let tShape : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), rfl⟩
  let sShape : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), rfl⟩
  let rShape : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), rfl⟩
  ∀ (T : Std tShape) (S : Std sShape) (R : Std rShape),
    (∀ i : Fin 4, (Equiv.symm (Subtype.val T) i).val = ![(0, 0), (1, 0), (2, 0), (0, 1)] i) →
    (∀ i : Fin 4, (Equiv.symm (Subtype.val S) i).val = ![(0, 0), (0, 1), (1, 0), (1, 1)] i) →
    (∀ i : Fin 4, (Equiv.symm (Subtype.val R) i).val = ![(0, 0), (0, 1), (0, 2), (1, 0)] i) →
    ∀ g : MonoidHom G H,
      (∀ i : Fin 3, g (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) →
      ∀ (basis : Module.Basis (Fin 24) Complex V)
          (dd : Fin 3 → Module.End Complex P) (ρ : AlgHom Complex H (Module.End Complex V)),
        (∀ k : Fin 24,
          let (a, b, c) := exponents k
          basis k = q (z 1 ^ a.val * z 2 ^ b.val * z 3 ^ c.val)) →
        (∀ (i : Fin 3) (f : P),
          (z (Fin.castSucc i) - z (Fin.succ i)) * dd i f = f - σ i f) →
        (∀ j : Fin 4, ρ (x j) = -Z j) →
        (∀ (i : Fin 3) (f : P), ρ (s i) (q f) = q (σ i f + dd i f)) →
        let ι : AlgHom Complex K H := MonoidAlgebra.lift Complex H G g
        let groupTerm : G → K := fun w => MonoidAlgebra.single w 1
        let swapTerm : Fin 4 → Fin 4 → K := fun i j => groupTerm (Equiv.swap i j)
        let embed := Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := 3))
        let A : K := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin 3))) (fun w =>
          (Int.cast (Equiv.Perm.sign w).val : Complex) • groupTerm (embed w))
        let B : K := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin 3))) (fun w =>
          groupTerm (embed w))
        let J₃ := swapTerm 0 2 + swapTerm 1 2
        let J₄ := swapTerm 0 3 + swapTerm 1 3 + swapTerm 2 3
        let eT := SeminormalTableauProjector 4 (by decide) tShape T
        let eS := SeminormalTableauProjector 4 (by decide) sShape S
        let eR := SeminormalTableauProjector 4 (by decide) rShape R
        let v : Module.End Complex V → Fin 5 → Complex := fun L =>
          ![basis.repr (L (q (z 3))) 0,
            basis.repr (L (q (z 3 ^ 2))) 0,
            basis.repr (L (q (z 3 ^ 3))) 0,
            basis.repr (L (q (z 3))) 1,
            basis.repr (L (q (z 3 ^ 2))) 1]
        let weights : Fin 5 → Complex := ![-48, -62, 16, 8, 11]
        let ell : Module.End Complex V → Complex := fun L =>
          Finset.sum Finset.univ (fun j : Fin 5 => weights j * v L j)
        let L : Module.End Complex V → Module.End Complex V :=
          fun M => ρ (ι eT) * M * ρ (ι eR)
        let M : Fin 2 × Fin 3 × Fin 4 → Module.End Complex V :=
          fun a => Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val
        let W := ρ (ι eT * x 0 * ι eS * x 0 * ι eR)
        let rows : Fin 4 → Fin 5 → Complex :=
          ![![1 / 4, -1 / 6, 0, 2 / 3, -1 / 3],
            ![0, -1 / 24, 0, 1 / 4, -5 / 12],
            ![-1 / 24, 0, 0, -1 / 4, 0],
            ![-1 / 16, 1 / 24, -1 / 96, -3 / 8, 1 / 4]]
        eT = ((1 / 6 : Complex) • A) * ((1 / 4 : Complex) • (J₄ + 3)) ∧
        eR = ((1 / 6 : Complex) • B) * ((1 / 4 : Complex) • (3 - J₄)) ∧
        eS = (1 / 24 : Complex) • ((1 + swapTerm 0 1) * (2 - J₃) * (4 - J₄ ^ 2)) ∧
        (∀ a : Fin 2 × Fin 3 × Fin 4,
          v (L (M a)) = (if a.1 = 1 ∧ a.2.1 = 2 then rows a.2.2 else 0) ∧
          ell (L (M a)) = 0) ∧
        v W = ![1 / 24, -1 / 24, 0, 1 / 12, -1 / 12] ∧
        ell W = 1 / 3 ∧ ell W ≠ 0 ∧
        (∀ F ∈ Algebra.adjoin Complex (Set.range Z), ell (L F) = 0)
