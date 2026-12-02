import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.VecNotation

noncomputable def DegenerateAffineHeckeAlgebra :
∀ d : Nat,
  let G := Sum (Fin d) (Fin (d - 1))
  let F := FreeAlgebra Complex G
  Sigma fun I : TwoSidedIdeal F =>
    Prod (AlgHom Complex F (RingCon.Quotient (TwoSidedIdeal.ringCon I)))
      (Prod (Module.Basis (FreeMonoid G) Complex F)
        (∀ (A : Type*) [Semiring A] [Algebra Complex A] (f : G → A),
          Unique { φ : AlgHom Complex F A //
            ∀ g : G, φ (FreeAlgebra.ι Complex g) = f g })) :=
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

noncomputable def DominanceOnPartitions :
∀ n : Nat,
    let Partition := {d : YoungDiagram // YoungDiagram.card d = n}
    let prefixSum := fun (d : Partition) (r : Nat) =>
      Finset.sum (Finset.range r) (YoungDiagram.rowLen d.val)
    Sigma fun (order : PartialOrder Partition) =>
      {incomparable : Partition → Partition → Prop //
        (∀ lam mu : Partition,
          @LE.le Partition order.toLE mu lam ↔
            ∀ r : Nat, 1 ≤ r → prefixSum mu r ≤ prefixSum lam r) ∧
        (∀ lam mu : Partition,
          @LT.lt Partition order.toLT mu lam ↔
            @LE.le Partition order.toLE mu lam ∧ lam ≠ mu) ∧
        (∀ lam mu : Partition,
          incomparable lam mu ↔
            (¬ @LE.le Partition order.toLE mu lam) ∧
            (¬ @LE.le Partition order.toLE lam mu)) ∧
        (∀ d : Partition, ∀ i : Nat,
          (YoungDiagram.rowLens d.val).length ≤ i → YoungDiagram.rowLen d.val i = 0) ∧
        (∀ d : Partition, ∀ r : Nat,
          (YoungDiagram.rowLens d.val).length ≤ r → prefixSum d r = n) } :=
by
  intro n
  let Partition := {d : YoungDiagram // YoungDiagram.card d = n}
  let prefixSum := fun (d : Partition) (r : Nat) =>
    Finset.sum (Finset.range r) (YoungDiagram.rowLen d.val)
  have row_index_lt (d : Partition) (c : Nat × Nat) (hc : c ∈ d.val.cells) :
      c.1 < (YoungDiagram.rowLens d.val).length := by
    rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
    exact YoungDiagram.up_left_mem d.val (Nat.le_refl _) (Nat.zero_le _) hc
  have padded (d : Partition) (i : Nat) (hi : (YoungDiagram.rowLens d.val).length ≤ i) :
      YoungDiagram.rowLen d.val i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    have hc : (i, 0) ∈ d.val.cells := YoungDiagram.mem_iff_lt_rowLen.mpr h
    exact Nat.not_lt_of_ge hi (row_index_lt d (i, 0) hc)
  have full (d : Partition) (r : Nat) (hr : (YoungDiagram.rowLens d.val).length ≤ r) :
      prefixSum d r = n := by
    have rows : ∀ c ∈ d.val.cells, c.1 ∈ Finset.range r :=
      fun c hc => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (row_index_lt d c hc) hr)
    have total := Finset.card_eq_sum_card_fiberwise rows
    change d.val.cells.card =
      Finset.sum (Finset.range r) (fun i => (YoungDiagram.row d.val i).card)
      at total
    simp only [← YoungDiagram.rowLen_eq_card] at total
    exact total.symm.trans d.property
  let precedes := fun (mu lam : Partition) =>
    ∀ r : Fin (max (YoungDiagram.rowLens mu.val).length (YoungDiagram.rowLens lam.val).length + 1),
      prefixSum mu r.val ≤ prefixSum lam r.val
  have precedes_iff (mu lam : Partition) :
      precedes mu lam ↔ ∀ r : Nat, 1 ≤ r → prefixSum mu r ≤ prefixSum lam r := by
    constructor
    · intro h r _
      let stop := max (YoungDiagram.rowLens mu.val).length (YoungDiagram.rowLens lam.val).length
      by_cases hr : r ≤ stop
      · exact h ⟨r, Nat.lt_succ_of_le hr⟩
      · have hs : stop ≤ r := Nat.le_of_lt (Nat.lt_of_not_ge hr)
        rw [full mu r (Nat.le_trans (Nat.le_max_left _ _) hs),
          full lam r (Nat.le_trans (Nat.le_max_right _ _) hs)]
    · intro h r
      by_cases hr : 1 ≤ r.val
      · exact h r.val hr
      · have hz : r.val = 0 := Nat.eq_zero_of_not_pos hr
        simp [prefixSum, hz]
  have antisymm (mu lam : Partition) (h₁ : precedes mu lam) (h₂ : precedes lam mu) :
      mu = lam := by
    have eq_prefix (r : Nat) : prefixSum mu r = prefixSum lam r := by
      cases r with
      | zero => simp [prefixSum]
      | succ r =>
        exact Nat.le_antisymm ((precedes_iff mu lam).mp h₁ _ (Nat.succ_pos _))
          ((precedes_iff lam mu).mp h₂ _ (Nat.succ_pos _))
    have eq_row (i : Nat) : YoungDiagram.rowLen mu.val i = YoungDiagram.rowLen lam.val i := by
      have hs := eq_prefix (i + 1)
      change Finset.sum (Finset.range (i + 1)) (YoungDiagram.rowLen mu.val) =
        Finset.sum (Finset.range (i + 1)) (YoungDiagram.rowLen lam.val) at hs
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hs
      change prefixSum mu i + YoungDiagram.rowLen mu.val i =
        prefixSum lam i + YoungDiagram.rowLen lam.val i at hs
      rw [eq_prefix i] at hs
      exact Nat.add_left_cancel hs
    apply Subtype.ext
    apply YoungDiagram.ext
    apply Finset.ext
    intro ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, eq_row i]
  let order : PartialOrder Partition :=
    { le := precedes
      lt := fun mu lam => precedes mu lam ∧ lam ≠ mu
      le_refl := fun d r => Nat.le_refl (prefixSum d r.val)
      le_trans := fun a b c hab hbc => (precedes_iff a c).mpr fun r hr =>
        Nat.le_trans ((precedes_iff a b).mp hab r hr) ((precedes_iff b c).mp hbc r hr)
      lt_iff_le_not_ge := by
        intro mu lam
        constructor
        · exact fun ⟨h, hne⟩ => ⟨h, fun h' => hne (antisymm lam mu h' h)⟩
        · rintro ⟨h, hnot⟩
          exact ⟨h, fun e => hnot (e ▸ h)⟩
      le_antisymm := antisymm }
  exact ⟨order, ⟨fun lam mu => (¬ precedes mu lam) ∧ (¬ precedes lam mu),
    fun lam mu => precedes_iff mu lam, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, padded, full⟩⟩

noncomputable def StandardYoungTableau :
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
    (∀ (n : Nat) (shape : Shape n), count n shape = Nat.card (Std n shape))) :=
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

noncomputable def TableauRowColumnStabilizers :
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
      σ ∈ C ↔ ∀ c : Cell, colIndex (Equiv.symm e ((relabel σ) c)) = colIndex c)) :=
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

noncomputable def ReviewedEndpoint : Prop :=
let presentation := fun n : Nat => _root_.DegenerateAffineHeckeAlgebra.{0} n
let H := fun n : Nat => RingCon.Quotient (TwoSidedIdeal.ringCon (presentation n).1)
let Pol := fun n : Nat => MvPolynomial (Fin n) Complex
let W := fun n : Nat => Equiv.Perm (Fin n)
let x := fun (n : Nat) (j : Fin n) =>
  (presentation n).2.1 (FreeAlgebra.ι Complex (Sum.inl j : Sum (Fin n) (Fin (n - 1))))
let s := fun (n : Nat) (i : Fin (n - 1)) =>
  (presentation n).2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin n) (Fin (n - 1))))
let adjacent := fun (n : Nat) (i : Fin (n - 1)) =>
  Equiv.swap
    (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
    (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n)
let onGenerators := fun (n : Nat) (perm : MonoidHom (W n) (H n))
    (dot : AlgHom Complex (Pol n) (H n)) =>
  (∀ i : Fin (n - 1), perm (adjacent n i) = s n i) ∧
  (∀ j : Fin n, dot (MvPolynomial.X j) = x n j)
let Shape := fun n : Nat => { d : YoungDiagram // YoungDiagram.card d = n }
let Std := fun (n : Nat) (d : Shape n) =>
  { U : _root_.StandardYoungTableau.1 n d // _root_.StandardYoungTableau.2.1 n d U }
let cover := fun (n : Nat) (d e : Shape n) =>
  let order := (_root_.DominanceOnPartitions n).1
  let strict := @LT.lt (Shape n) order.toLT
  strict d e ∧ ¬ ∃ f : Shape n, strict d f ∧ strict f e
let rowColumn := fun (n : Nat) (perm : MonoidHom (W n) (H n))
    (d : Shape n) (U : Std n d) =>
  let stabilizers := _root_.TableauRowColumnStabilizers n d U.val
  let rows := stabilizers.2.2.1
  let cols := stabilizers.2.2.2.1
  let sumOver := fun (p : W n → Prop) (f : W n → H n) =>
    Finset.sum (@Finset.filter (W n) p (Classical.decPred p) Finset.univ) f
  let hooks := Finset.prod (YoungDiagram.cells d.val) (fun c =>
    (YoungDiagram.rowLen d.val c.1 - c.2) + (YoungDiagram.colLen d.val c.2 - c.1) - 1)
  ((hooks : Complex)⁻¹) •
    (sumOver (fun w => w ∈ rows) (fun w => perm w) *
      sumOver (fun w => w ∈ cols) (fun w =>
        ((Units.val (Equiv.Perm.sign w) : Int) : Complex) • perm w))
let Crc : Prop :=
  ∀ n : Nat, 0 < n →
    ∃ (perm : MonoidHom (W n) (H n)) (dot : AlgHom Complex (Pol n) (H n)),
      onGenerators n perm dot ∧
      ∀ (dT dS dR : Shape n), cover n dT dS → cover n dS dR →
        ∀ (T : Std n dT) (S : Std n dS) (R : Std n dR) (P Q : Pol n),
          let eT := rowColumn n perm dT T
          let eS := rowColumn n perm dS S
          let eR := rowColumn n perm dR R
          ∃ F : Pol n, eT * dot P * eS * dot Q * eR = eT * dot F * eR
let layout := fun (d : Shape 4) (U : Std 4 d) (pos : Fin 4 → Nat × Nat) =>
  let labeling : { c : Nat × Nat // c ∈ YoungDiagram.cells d.val } ≃ Fin 4 := U.val
  ∀ k : Fin 4, (Equiv.symm labeling k).val = pos k
(¬ Crc) ∧
  ∃ (perm : MonoidHom (W 4) (H 4)) (dot : AlgHom Complex (Pol 4) (H 4))
    (dT dS dR : Shape 4) (T : Std 4 dT) (S : Std 4 dS) (R : Std 4 dR),
    onGenerators 4 perm dot ∧
    cover 4 dT dS ∧ cover 4 dS dR ∧
    layout dT T ![(0, 0), (1, 0), (2, 0), (0, 1)] ∧
    layout dS S ![(0, 0), (0, 1), (1, 0), (1, 1)] ∧
    layout dR R ![(0, 0), (0, 1), (0, 2), (1, 0)] ∧
    let eT := rowColumn 4 perm dT T
    let eS := rowColumn 4 perm dS S
    let eR := rowColumn 4 perm dR R
    ∀ F : Pol 4, eT * x 4 0 * eS * x 4 0 * eR ≠ eT * dot F * eR
