import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable section

def StandardYoungTableau :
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

def DominanceOnPartitions :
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

def DegenerateAffineHeckeAlgebra :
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

def SeminormalTableauProjector :
∀ (n : Nat), 0 < n →
  ∀ (shape : { μ : YoungDiagram // YoungDiagram.card μ = n }),
    { t : StandardYoungTableau.1 n shape // StandardYoungTableau.2.1 n shape t } →
      MonoidAlgebra Complex (Equiv.Perm (Fin n)) :=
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

def ReviewedEndpoint : Prop :=
let Shape := fun n : Nat => {d : YoungDiagram // YoungDiagram.card d = n}
let Std := fun (n : Nat) (d : Shape n) =>
  {t : StandardYoungTableau.1 n d // StandardYoungTableau.2.1 n d t}
let Covers := fun (n : Nat) (a b : Shape n) =>
  let lt := @LT.lt (Shape n) (DominanceOnPartitions n).1.toLT
  lt a b ∧ ¬ ∃ c : Shape n, lt a c ∧ lt c b
let H := fun k : Nat =>
  RingCon.Quotient (TwoSidedIdeal.ringCon (DegenerateAffineHeckeAlgebra.{0} (k + 1)).1)
let dot (k : Nat) (i : Fin (k + 1)) : H k :=
  (DegenerateAffineHeckeAlgebra.{0} (k + 1)).2.1
    (FreeAlgebra.ι Complex (Sum.inl i : Sum (Fin (k + 1)) (Fin k)))
let reflection (k : Nat) (i : Fin k) : H k :=
  (DegenerateAffineHeckeAlgebra.{0} (k + 1)).2.1
    (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin (k + 1)) (Fin k)))
let adjacent := fun (k : Nat) (i : Fin k) => Equiv.swap (Fin.castSucc i) (Fin.succ i)
let word := fun (k : Nat) (w : Equiv.Perm (Fin (k + 1))) =>
  Classical.choose (show ∃ u : FreeMonoid (Fin k), FreeMonoid.lift (adjacent k) u = w from by
    have hw : w ∈ MonoidHom.mrange (FreeMonoid.lift (adjacent k)) := by
      rw [FreeMonoid.mrange_lift, Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    exact hw)
let e (k : Nat) (d : Shape (k + 1)) (t : Std (k + 1) d) : H k :=
  Finsupp.sum (MonoidAlgebra.coeff
    (SeminormalTableauProjector (k + 1) (Nat.succ_pos k) d t))
    (fun w (c : Complex) => c • FreeMonoid.lift (reflection k) (word k w))
let eval (k : Nat) (P : MvPolynomial (Fin (k + 1)) Complex) : H k :=
  Finsupp.sum (AddMonoidAlgebra.coeff P)
    (fun a (c : Complex) => c • List.prod (List.ofFn (fun i => dot k i ^ a i)))
let Csn : Prop :=
  ∀ (k : Nat) (lam μ ν : Shape (k + 1)),
    Covers (k + 1) lam μ → Covers (k + 1) μ ν →
    ∀ (T : Std (k + 1) lam) (S : Std (k + 1) μ) (R : Std (k + 1) ν)
      (P Q : MvPolynomial (Fin (k + 1)) Complex),
      ∃ F : MvPolynomial (Fin (k + 1)) Complex,
        e k lam T * eval k P * e k μ S * eval k Q * e k ν R =
          e k lam T * eval k F * e k ν R
let tShape : Shape 4 := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), rfl⟩
let sShape : Shape 4 := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), rfl⟩
let rShape : Shape 4 := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), rfl⟩
(¬ Csn) ∧
  ∃ (T : Std 4 tShape) (S : Std 4 sShape) (R : Std 4 rShape),
    (∀ i : Fin 4, (Equiv.symm (Subtype.val T) i).val = ![(0, 0), (1, 0), (2, 0), (0, 1)] i) ∧
    (∀ i : Fin 4, (Equiv.symm (Subtype.val S) i).val = ![(0, 0), (0, 1), (1, 0), (1, 1)] i) ∧
    (∀ i : Fin 4, (Equiv.symm (Subtype.val R) i).val = ![(0, 0), (0, 1), (0, 2), (1, 0)] i) ∧
    Covers 4 tShape sShape ∧ Covers 4 sShape rShape ∧
    ∀ F : MvPolynomial (Fin 4) Complex,
      e 3 tShape T * dot 3 0 * e 3 sShape S * dot 3 0 * e 3 rShape R ≠
        e 3 tShape T * eval 3 F * e 3 rShape R
