import StandardYoungTableau

import Mathlib.Basic.Complex.Basic

import Mathlib.Data.Fin.VecNotation

import Mathlib.GroupTheory.Perm.Sign

import Mathlib.LinearAlgebra.FreeAlgebra

import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.RingTheory.TwoSidedIdeal.Operations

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


noncomputable def TableauRowColumnStabilizers : (∀ (n : Nat) (shape : { μ : YoungDiagram // YoungDiagram.card μ = n })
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


noncomputable def RowColumnSeparatingCertificate : Prop :=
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
