import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation
import StandardYoungTableau

noncomputable def DegenerateAffineHeckeAlgebra : (∀ d : Nat,
  let G := Sum (Fin d) (Fin (d - 1))
  let F := FreeAlgebra Complex G
  Sigma fun I : TwoSidedIdeal F =>
    Prod (AlgHom Complex F (RingCon.Quotient (TwoSidedIdeal.ringCon I)))
      (Prod (Module.Basis (FreeMonoid G) Complex F)
        (∀ (A : Type*) [Semiring A] [Algebra Complex A] (f : G → A),
          Unique { φ : AlgHom Complex F A //
            ∀ g : G, φ (FreeAlgebra.ι Complex g) = f g }))) :=
fun d =>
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
          ((FreeAlgebra.lift_unique f φ.val).mp (funext φ.property)) }⟩

section
variable (TableauRowColumnStabilizers : (∀ (n : Nat) (shape : { μ : YoungDiagram // YoungDiagram.card μ = n })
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
      σ ∈ C ↔ ∀ c : Cell, colIndex (Equiv.symm e ((relabel σ) c)) = colIndex c))))

def ParabolicSandwichFactorization : Prop :=
let D := DegenerateAffineHeckeAlgebra.{0} 4
let H := RingCon.Quotient (TwoSidedIdeal.ringCon D.1)
let x : Fin 4 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inl i : Sum (Fin 4) (Fin 3)))
let s : Fin 3 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
let eval : MvPolynomial (Fin 4) Complex → H := fun f =>
  Finset.sum (MvPolynomial.support f) fun a =>
    AddMonoidAlgebra.coeff f a • List.prod (List.ofFn (fun i : Fin 4 => x i ^ a i))
let Shape := { μ : YoungDiagram // YoungDiagram.card μ = 4 }
let shapeT : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), by decide⟩
let shapeS : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), by decide⟩
let shapeR : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), by decide⟩
let cell := fun (shape : Shape) (U : StandardYoungTableau.1 4 shape) (i : Fin 4) =>
  Subtype.val (Equiv.symm U i)
let hookProduct := fun (shape : Shape) =>
  Finset.prod (YoungDiagram.cells (Subtype.val shape)) fun c =>
    1 + (YoungDiagram.rowLen (Subtype.val shape) c.1 - (c.2 + 1)) +
        (YoungDiagram.colLen (Subtype.val shape) c.2 - (c.1 + 1))
let W := Equiv.Perm (Fin 4)
∃ g : MonoidHom W H,
  (∀ i : Fin 3, g (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) ∧
  let sign := fun w : W => ((Equiv.Perm.sign w : Int) : Complex)
  let J : Finset W := Finset.filter (fun w : W => w 3 = 3) Finset.univ
  let t := g (Equiv.swap (0 : Fin 4) 3)
  let A : H := Finset.sum J fun w => sign w • g w
  let B : H := Finset.sum J fun w => g w
  let rc := fun (shape : Shape) (U : StandardYoungTableau.1 4 shape) =>
    let stabilizers := TableauRowColumnStabilizers 4 shape U
    let rows := stabilizers.2.2.1
    let cols := stabilizers.2.2.2.1
    let rowPerms : Finset W := @Finset.filter W (fun w => w ∈ rows) (Classical.decPred _) Finset.univ
    let colPerms : Finset W := @Finset.filter W (fun w => w ∈ cols) (Classical.decPred _) Finset.univ
    ((hookProduct shape : Complex)⁻¹) •
      (Finset.sum rowPerms (fun w => g w) * Finset.sum colPerms (fun w => sign w • g w))
  (∃ (T : StandardYoungTableau.1 4 shapeT) (S : StandardYoungTableau.1 4 shapeS)
      (R : StandardYoungTableau.1 4 shapeR),
    StandardYoungTableau.2.1 4 shapeT T ∧ StandardYoungTableau.2.1 4 shapeS S ∧
    StandardYoungTableau.2.1 4 shapeR R ∧
    cell shapeT T = ![(0, 0), (1, 0), (2, 0), (0, 1)] ∧
    cell shapeS S = ![(0, 0), (0, 1), (1, 0), (1, 1)] ∧
    cell shapeR R = ![(0, 0), (0, 1), (0, 2), (1, 0)] ∧
    hookProduct shapeT = 8 ∧ hookProduct shapeS = 12 ∧ hookProduct shapeR = 8 ∧
    rc shapeT T = ((8 : Complex)⁻¹) • ((1 + t) * A) ∧
    rc shapeS S = ((12 : Complex)⁻¹) •
      ((1 + g (Equiv.swap (0 : Fin 4) 1)) * (1 + g (Equiv.swap (2 : Fin 4) 3)) *
       (1 - g (Equiv.swap (0 : Fin 4) 2)) * (1 - g (Equiv.swap (1 : Fin 4) 3))) ∧
    rc shapeR R = ((8 : Complex)⁻¹) • (B * (1 - t))) ∧
  ∀ F : MvPolynomial (Fin 4) Complex, ∃ DF : MvPolynomial (Fin 4) Complex,
    A * eval F * B = eval DF * B
end
