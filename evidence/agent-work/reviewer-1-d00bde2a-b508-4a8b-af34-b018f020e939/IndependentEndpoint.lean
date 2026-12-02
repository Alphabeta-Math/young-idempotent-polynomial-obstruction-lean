import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fin.VecNotation
import StandardYoungTableau

private noncomputable def registeredTableau : (let Shape := fun n : Nat => { μ : YoungDiagram // YoungDiagram.card μ = n }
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
    (∀ (n : Nat) (shape : Shape n), count n shape = Nat.card (Std n shape)))) :=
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
example : StandardYoungTableau = registeredTableau := rfl

private noncomputable def DegenerateAffineHeckeAlgebra : (∀ d : Nat,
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

private noncomputable def TableauRowColumnStabilizers : (∀ (n : Nat) (shape : { μ : YoungDiagram // YoungDiagram.card μ = n })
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
      σ ∈ C ↔ ∀ c : Cell, colIndex (Equiv.symm e ((relabel σ) c)) = colIndex c))) :=
fun n shape t =>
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
      σ ∈ C ↔ ∀ c : Cell, colIndex (Equiv.symm e ((relabel σ) c)) = colIndex c from stabilizerRelabel colIndex)⟩⟩

def translatedEndpoint : Prop :=
let D := DegenerateAffineHeckeAlgebra.{0} 4
let H := RingCon.Quotient (TwoSidedIdeal.ringCon D.1)
let x : Fin 4 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inl i : Sum (Fin 4) (Fin 3)))
let s : Fin 3 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
let dotMonomial := fun (a : Fin 4 → Nat) =>
  List.prod (List.ofFn (fun i : Fin 4 => x i ^ a i))
let eval : MvPolynomial (Fin 4) Complex → H := fun f =>
  Finset.sum (MvPolynomial.support f) fun a =>
    AddMonoidAlgebra.coeff f a • dotMonomial a
let Shape := { μ : YoungDiagram // YoungDiagram.card μ = 4 }
let shapeT : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), by decide⟩
let shapeS : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), by decide⟩
let shapeR : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), by decide⟩
let strictDom := fun (d e : Shape) =>
  d ≠ e ∧ ∀ k : Nat,
    Finset.sum (Finset.range k) (YoungDiagram.rowLen d.val) ≤
      Finset.sum (Finset.range k) (YoungDiagram.rowLen e.val)
let cover := fun (d e : Shape) =>
  strictDom d e ∧ ¬ ∃ f : Shape, strictDom d f ∧ strictDom f e
let cell := fun (shape : Shape) (U : StandardYoungTableau.1 4 shape) (i : Fin 4) =>
  Subtype.val (Equiv.symm U i)
let hookProduct := fun (shape : Shape) =>
  Finset.prod (YoungDiagram.cells (Subtype.val shape)) fun c =>
    1 + (YoungDiagram.rowLen (Subtype.val shape) c.1 - (c.2 + 1)) +
        (YoungDiagram.colLen (Subtype.val shape) c.2 - (c.1 + 1))
let G := Equiv.Perm (Fin 4)
∃ (g : MonoidHom G H) (b : Module.Basis ((Fin 4 → Nat) × G) Complex H)
    (T : StandardYoungTableau.1 4 shapeT) (S : StandardYoungTableau.1 4 shapeS)
    (R : StandardYoungTableau.1 4 shapeR),
  let sign := fun w : G => ((Equiv.Perm.sign w : Int) : Complex)
  let J : Finset G := Finset.filter (fun w : G => w 3 = 3) Finset.univ
  let t := g (Equiv.swap (0 : Fin 4) 3)
  let A : H := Finset.sum J fun w => sign w • g w
  let B : H := Finset.sum J fun w => g w
  let rc := fun (shape : Shape) (U : StandardYoungTableau.1 4 shape) =>
    let stabilizers := TableauRowColumnStabilizers 4 shape U
    let rows := stabilizers.2.2.1
    let cols := stabilizers.2.2.2.1
    let rowPerms : Finset G := @Finset.filter G (fun w => w ∈ rows) (Classical.decPred _) Finset.univ
    let colPerms : Finset G := @Finset.filter G (fun w => w ∈ cols) (Classical.decPred _) Finset.univ
    ((hookProduct shape : Complex)⁻¹) •
      (Finset.sum rowPerms (fun w => g w) * Finset.sum colPerms (fun w => sign w • g w))
  let eT := rc shapeT T
  let eS := rc shapeS S
  let eR := rc shapeR R
  let triple := eT * x 0 * eS * x 0 * eR
  let degree := fun (u : H) =>
    Finset.sup (Finsupp.support (Module.Basis.repr b u))
      (fun aw => Finset.sum Finset.univ aw.1)
  let squareExponent : Fin 4 → Nat := fun i => if i = 0 then 2 else 0
  let coeff := Module.Basis.repr b triple (squareExponent, Equiv.swap (2 : Fin 4) 3)
  (∀ i : Fin 3, g (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) ∧
  (∀ (a : Fin 4 → Nat) (w : G), b (a, w) = dotMonomial a * g w) ∧
  StandardYoungTableau.2.1 4 shapeT T ∧ StandardYoungTableau.2.1 4 shapeS S ∧
  StandardYoungTableau.2.1 4 shapeR R ∧
  cell shapeT T = ![(0, 0), (1, 0), (2, 0), (0, 1)] ∧
  cell shapeS S = ![(0, 0), (0, 1), (1, 0), (1, 1)] ∧
  cell shapeR R = ![(0, 0), (0, 1), (0, 2), (1, 0)] ∧
  cover shapeT shapeS ∧ cover shapeS shapeR ∧
  hookProduct shapeT = 8 ∧ hookProduct shapeS = 12 ∧ hookProduct shapeR = 8 ∧
  eT = ((8 : Complex)⁻¹) • ((1 + t) * A) ∧
  eS = ((12 : Complex)⁻¹) •
    ((1 + g (Equiv.swap (0 : Fin 4) 1)) * (1 + g (Equiv.swap (2 : Fin 4) 3)) *
     (1 - g (Equiv.swap (0 : Fin 4) 2)) * (1 - g (Equiv.swap (1 : Fin 4) 3))) ∧
  eR = ((8 : Complex)⁻¹) • (B * (1 - t)) ∧
  degree triple = 2 ∧ coeff = (1 : Complex) / 256 ∧ coeff ≠ 0 ∧
  (∀ F : MvPolynomial (Fin 4) Complex,
    let sandwich := eT * eval F * eR
    sandwich ≠ 0 → 3 ≤ degree sandwich)
