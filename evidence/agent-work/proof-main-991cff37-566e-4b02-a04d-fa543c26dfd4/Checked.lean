import Proofs.SeminormalSeparatingCertificate
import Proofs.DegenerateAffineHeckeAlgebra
import Proofs.DominanceOnPartitions
import Proofs.SeminormalTableauProjector
import Proofs.CoinvariantModel

set_option maxHeartbeats 2000000

namespace SeminormalFailure

open scoped BigOperators

noncomputable section

-- The layouts in (6) define inverse labelings. Check adjacency in each row
-- and column, and enumerate the five positive decreasing row lists of size four.
-- These checks adapt the layout and prefix calculations inside the sibling
-- RowColumnSeparatingCertificate and depend only on the layouts and dominance order.
private abbrev Shape := { μ : YoungDiagram // YoungDiagram.card μ = 4 }
private abbrev Cells (shape : Shape) := { c : Nat × Nat // c ∈ shape.1.cells }

private def shapeT : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), by decide⟩
private def shapeS : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), by decide⟩
private def shapeR : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), by decide⟩

private abbrev cellsT : Fin 4 → Nat × Nat := ![(0, 0), (1, 0), (2, 0), (0, 1)]
private abbrev cellsS : Fin 4 → Nat × Nat := ![(0, 0), (0, 1), (1, 0), (1, 1)]
private abbrev cellsR : Fin 4 → Nat × Nat := ![(0, 0), (0, 1), (0, 2), (1, 0)]

private def cell (shape : Shape) (U : StandardYoungTableau.1 4 shape) (i : Fin 4) :
    Nat × Nat := (U.symm i).val

private def tableau (shape : Shape) (c : Fin 4 → Nat × Nat)
    (hc : ∀ i, c i ∈ shape.1.cells) (hi : Function.Injective c) :
    StandardYoungTableau.1 4 shape :=
  (Equiv.ofBijective (fun i => (⟨c i, hc i⟩ : Cells shape))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hi (congrArg Subtype.val h),
        by rw [Fintype.card_fin, Fintype.card_coe]; exact shape.2.symm⟩)).symm

private def T : StandardYoungTableau.1 4 shapeT :=
  tableau shapeT cellsT (by decide) (by decide)
private def S : StandardYoungTableau.1 4 shapeS :=
  tableau shapeS cellsS (by decide) (by decide)
private def R : StandardYoungTableau.1 4 shapeR :=
  tableau shapeR cellsR (by decide) (by decide)

private theorem standard_of_cells (shape : Shape) (U : StandardYoungTableau.1 4 shape)
    (c : Fin 4 → Nat × Nat) (hc : cell shape U = c)
    (hrow : ∀ a b, (c b).1 = (c a).1 → (c b).2 = (c a).2 + 1 → a < b)
    (hcol : ∀ a b, (c b).1 = (c a).1 + 1 → (c b).2 = (c a).2 → a < b) :
    StandardYoungTableau.2.1 4 shape U := by
  let e : Cells shape ≃ Fin 4 := U
  have readCell (p : Cells shape) : c (e p) = p.val := by
    rw [← hc]
    exact congrArg Subtype.val (e.symm_apply_apply p)
  constructor
  · intro i j h h'
    change e ⟨(i, j), h⟩ < e ⟨(i, j + 1), h'⟩
    apply hrow
    · rw [readCell, readCell]
    · rw [readCell, readCell]
  · intro i j h h'
    change e ⟨(i, j), h⟩ < e ⟨(i + 1, j), h'⟩
    apply hcol
    · rw [readCell, readCell]
    · rw [readCell, readCell]

private theorem standard_T : StandardYoungTableau.2.1 4 shapeT T :=
  standard_of_cells shapeT T cellsT rfl (by decide) (by decide)
private theorem standard_S : StandardYoungTableau.2.1 4 shapeS S :=
  standard_of_cells shapeS S cellsS rfl (by decide) (by decide)
private theorem standard_R : StandardYoungTableau.2.1 4 shapeR R :=
  standard_of_cells shapeR R cellsR rfl (by decide) (by decide)

private def shapeBottom : Shape := ⟨YoungDiagram.ofRowLens [1, 1, 1, 1] (by decide), by decide⟩
private def shapeTop : Shape := ⟨YoungDiagram.ofRowLens [4] (by decide), by decide⟩

private theorem classifyLists (l : List ℕ) (hs : l.SortedGE)
    (hp : ∀ x ∈ l, 0 < x) (ht : l.sum = 4) :
    l = [1, 1, 1, 1] ∨ l = [2, 1, 1] ∨ l = [2, 2] ∨ l = [3, 1] ∨ l = [4] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩⟩
  · simp at ht
  · simp_all
  · have hp' : 0 < a ∧ 0 < b := ⟨hp a (by simp), hp b (by simp)⟩
    have hab : b ≤ a := (List.pairwise_cons.mp hs.pairwise).1 b (by simp)
    simp only [List.sum_cons, List.sum_nil, List.cons.injEq, List.cons_ne_nil,
      and_false, and_true, or_false, add_zero] at ht ⊢
    omega
  · have hp' : 0 < a ∧ 0 < b ∧ 0 < c := ⟨hp a (by simp), hp b (by simp), hp c (by simp)⟩
    have hab : b ≤ a := (List.pairwise_cons.mp hs.pairwise).1 b (by simp)
    have hbc : c ≤ b := (List.pairwise_cons.mp (List.pairwise_cons.mp hs.pairwise).2).1 c (by simp)
    simp only [List.sum_cons, List.sum_nil, List.cons.injEq, List.cons_ne_nil,
      and_false, and_true, or_false, add_zero] at ht ⊢
    omega
  · have hp' : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d :=
      ⟨hp a (by simp), hp b (by simp), hp c (by simp), hp d (by simp)⟩
    simp only [List.sum_cons, List.sum_nil, List.cons.injEq, List.cons_ne_nil,
      and_false, and_true, or_false, add_zero] at ht ⊢
    omega
  · have hp' : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e :=
      ⟨hp a (by simp), hp b (by simp), hp c (by simp), hp d (by simp), hp e (by simp)⟩
    simp only [List.sum_cons] at ht
    omega

private theorem classifyShapes (d : Shape) :
    d = shapeBottom ∨ d = shapeT ∨ d = shapeS ∨ d = shapeR ∨ d = shapeTop := by
  have hs := classifyLists d.val.rowLens d.val.rowLens_sorted d.val.pos_of_mem_rowLens
    (d.val.sum_rowLens_eq_card.trans d.property)
  have attach {w : List ℕ} (h : d.val.rowLens = w) (hw : w.SortedGE) :
      d.val = YoungDiagram.ofRowLens w hw := by
    conv_lhs => rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := d.val)]
    congr
  rcases hs with h | h | h | h | h
  · exact Or.inl (Subtype.ext (attach h (by decide)))
  · exact Or.inr (Or.inl (Subtype.ext (attach h (by decide))))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (attach h (by decide)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (attach h (by decide))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (attach h (by decide))))))

private def rowPrefix (d : Shape) (k : Nat) := ∑ i ∈ Finset.range k, d.val.rowLen i
private def strictDom (d e : Shape) := d ≠ e ∧ ∀ k, rowPrefix d k ≤ rowPrefix e k
private def cover (d e : Shape) := strictDom d e ∧ ¬ ∃ f, strictDom d f ∧ strictDom f e

/- The five decreasing positive row lists exhaust size four. The registered
   dominance endpoint gives the common rowPrefix total after the last row. -/
private theorem shortDom (d e : Shape) (hd : d.val.rowLens.length ≤ 4)
    (he : e.val.rowLens.length ≤ 4) (hne : d ≠ e)
    (h : ∀ k : Fin 4, rowPrefix d k.val ≤ rowPrefix e k.val) : strictDom d e := by
  refine ⟨hne, fun k => ?_⟩
  by_cases hk : k < 4
  · exact h ⟨k, hk⟩
  · have full := (DominanceOnPartitions 4).2.property.2.2.2.2
    have h₁ := full d k (hd.trans (Nat.le_of_not_gt hk))
    have h₂ := full e k (he.trans (Nat.le_of_not_gt hk))
    change rowPrefix d k = 4 at h₁
    change rowPrefix e k = 4 at h₂
    rw [h₁, h₂]

private theorem length_shape {w : List ℕ} (hw : w.SortedGE) (hp : ∀ x ∈ w, 0 < x) :
    (YoungDiagram.ofRowLens w hw).rowLens.length = w.length :=
  YoungDiagram.rowLens_length_ofRowLens hp

private theorem coverTS : cover shapeT shapeS := by
  have hlenT : shapeT.val.rowLens.length ≤ 4 := by
    change (YoungDiagram.ofRowLens [2, 1, 1] (by decide)).rowLens.length ≤ 4
    rw [length_shape _ (by simp)]
    decide
  have hlenS : shapeS.val.rowLens.length ≤ 4 := by
    change (YoungDiagram.ofRowLens [2, 2] (by decide)).rowLens.length ≤ 4
    rw [length_shape _ (by simp)]
    decide
  refine ⟨shortDom _ _ hlenT hlenS (by
    intro h
    have e := congrArg (fun d => rowPrefix d 2) h
    exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, shapeS]; decide : rowPrefix shapeT 2 ≠ rowPrefix shapeS 2) e) (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, shapeS]; decide), ?_⟩
  rintro ⟨f, hTf, hfS⟩
  rcases classifyShapes f with rfl | rfl | rfl | rfl | rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeT]; decide : ¬ rowPrefix shapeT 1 ≤ rowPrefix shapeBottom 1) (hTf.2 1)
  · exact hTf.1 rfl
  · exact hfS.1 rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeR]; decide : ¬ rowPrefix shapeR 1 ≤ rowPrefix shapeS 1) (hfS.2 1)
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeTop]; decide : ¬ rowPrefix shapeTop 1 ≤ rowPrefix shapeS 1) (hfS.2 1)

private theorem coverSR : cover shapeS shapeR := by
  have hlenS : shapeS.val.rowLens.length ≤ 4 := by
    change (YoungDiagram.ofRowLens [2, 2] (by decide)).rowLens.length ≤ 4
    rw [length_shape _ (by simp)]
    decide
  have hlenR : shapeR.val.rowLens.length ≤ 4 := by
    change (YoungDiagram.ofRowLens [3, 1] (by decide)).rowLens.length ≤ 4
    rw [length_shape _ (by simp)]
    decide
  refine ⟨shortDom _ _ hlenS hlenR (by
    intro h
    have e := congrArg (fun d => rowPrefix d 1) h
    exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeR]; decide : rowPrefix shapeS 1 ≠ rowPrefix shapeR 1) e) (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeR]; decide), ?_⟩
  rintro ⟨f, hSf, hfR⟩
  rcases classifyShapes f with rfl | rfl | rfl | rfl | rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeBottom, shapeS]; decide : ¬ rowPrefix shapeS 1 ≤ rowPrefix shapeBottom 1) (hSf.2 1)
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, shapeS]; decide : ¬ rowPrefix shapeS 2 ≤ rowPrefix shapeT 2) (hSf.2 2)
  · exact hSf.1 rfl
  · exact hfR.1 rfl
  · exact (by simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeR, shapeTop]; decide : ¬ rowPrefix shapeTop 1 ≤ rowPrefix shapeR 1) (hfR.2 1)

private theorem cover_of_prefix (d e : Shape) (h : cover d e) :
    let lt := @LT.lt Shape (DominanceOnPartitions 4).1.toLT
    lt d e ∧ ¬ ∃ f : Shape, lt d f ∧ lt f e := by
  let lt := @LT.lt Shape (DominanceOnPartitions 4).1.toLT
  have strict_iff (a b : Shape) : lt a b ↔ strictDom a b := by
    have le_iff := (DominanceOnPartitions 4).2.property.1 b a
    have lt_iff := (DominanceOnPartitions 4).2.property.2.1 b a
    constructor
    · intro hab
      obtain ⟨hle, hne⟩ := lt_iff.mp hab
      refine ⟨hne.symm, fun k => ?_⟩
      cases k with
      | zero => simp [rowPrefix]
      | succ k => exact le_iff.mp hle (k + 1) (Nat.succ_pos k)
    · rintro ⟨hne, hp⟩
      exact lt_iff.mpr ⟨le_iff.mpr (fun k _ => hp k), hne.symm⟩
  refine ⟨(strict_iff d e).mpr h.1, ?_⟩
  rintro ⟨f, hdf, hfe⟩
  exact h.2 ⟨f, (strict_iff d f).mp hdf, (strict_iff f e).mp hfe⟩

-- The coefficient sum in the endpoint evaluates in the commuting dot
-- subalgebra. The list product fixes the order in the ambient algebra.
open scoped IsMulCommutative in
private theorem polynomial_apply (d : Nat) (P : MvPolynomial (Fin d) Complex) :
    DegenerateAffineHeckeAlgebra.polynomial Complex d P =
      Finsupp.sum (AddMonoidAlgebra.coeff P) (fun a c =>
        c • (List.ofFn (fun i => DegenerateAffineHeckeAlgebra.dot Complex i ^ a i)).prod) := by
  let A := Algebra.adjoin Complex (Set.range (DegenerateAffineHeckeAlgebra.dot Complex (d := d)))
  let : IsMulCommutative A := Algebra.isMulCommutative_adjoin Complex (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact DegenerateAffineHeckeAlgebra.dot_commute Complex i j)
  let y : Fin d → A := fun i => ⟨DegenerateAffineHeckeAlgebra.dot Complex i,
    Algebra.subset_adjoin (Set.mem_range_self i)⟩
  let φ := A.val.comp (MvPolynomial.aeval y)
  change φ P = _
  calc
    φ P = φ (∑ a ∈ P.support, MvPolynomial.monomial a (P.coeff a)) :=
      congrArg φ P.support_sum_monomial_coeff.symm
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      change A.val (MvPolynomial.aeval y (MvPolynomial.monomial a (P.coeff a))) = _
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        ← List.prod_ofFn, ← Algebra.smul_def, map_smul, map_list_prod, List.map_ofFn]
      rfl

end

end SeminormalFailure

theorem FailureForSeminormalIdempotents : (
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
) :=
(by
  intro Shape Std Covers H dot reflection adjacent word e eval Csn tShape sShape rShape
  classical
  /-
  The proof of Xiao’s Theorem 4 uses the coinvariant quotient and
  representation of Lemma 2. SeminormalSeparatingCertificate verifies (16)–(18)
  for the recursive projectors on the layouts (6). Its cyclic-commutant
  argument from Lemma 3 gives vanishing on the entire algebra of polynomial
  operators, including arbitrary complex coefficients and degrees, and the
  functional takes value 1/3 on the target.

  The Lean connectors below identify the endpoint's adjacent-word sums
  with the group algebra map and its dot sums with polynomial evaluation.
  In Zhou, MathOverflow 469530, “Some further observations,” vanishing on
  symmetric polynomials was used to infer vanishing on their generated
  ideal. Manuscript §4 finds the nonzero identity-permutation coefficient
  (x₁ − 2x₂ + x₃)/18 in the leading symbol of the three-strand corner
  e_column x₁ e_hook. PBW preserves its nonvanishing after multiplication
  by x₁ + x₂ + x₃. Here equality is transported along a verified algebra
  homomorphism into the coinvariant model.
  -/
  let T : Std 4 tShape := ⟨SeminormalFailure.T, SeminormalFailure.standard_T⟩
  let S : Std 4 sShape := ⟨SeminormalFailure.S, SeminormalFailure.standard_S⟩
  let R : Std 4 rShape := ⟨SeminormalFailure.R, SeminormalFailure.standard_R⟩
  have hT : ∀ i : Fin 4, (Equiv.symm (Subtype.val T) i).val =
      ![(0, 0), (1, 0), (2, 0), (0, 1)] i := fun _ => rfl
  have hS : ∀ i : Fin 4, (Equiv.symm (Subtype.val S) i).val =
      ![(0, 0), (0, 1), (1, 0), (1, 1)] i := fun _ => rfl
  have hR : ∀ i : Fin 4, (Equiv.symm (Subtype.val R) i).val =
      ![(0, 0), (0, 1), (0, 2), (1, 0)] i := fun _ => rfl
  have hTS : Covers 4 tShape sShape := SeminormalFailure.cover_of_prefix _ _
    SeminormalFailure.coverTS
  have hSR : Covers 4 sShape rShape := SeminormalFailure.cover_of_prefix _ _
    SeminormalFailure.coverSR
  let g : Equiv.Perm (Fin 4) →* H 3 := DegenerateAffineHeckeAlgebra.permutation Complex 4
  have hg (i : Fin 3) : g (adjacent 3 i) = reflection 3 i :=
    DegenerateAffineHeckeAlgebra.permutation_adjacent Complex 4 i
  have hLift : FreeMonoid.lift (reflection 3) = g.comp (FreeMonoid.lift (adjacent 3)) := by
    apply FreeMonoid.hom_eq
    intro i
    exact (hg i).symm
  have hWord (w : Equiv.Perm (Fin 4)) : FreeMonoid.lift (reflection 3) (word 3 w) = g w := by
    have hw : ∃ u : FreeMonoid (Fin 3), FreeMonoid.lift (adjacent 3) u = w := by
      have hm : w ∈ MonoidHom.mrange (FreeMonoid.lift (adjacent 3)) := by
        rw [FreeMonoid.mrange_lift, Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top _
      exact hm
    have hChosen : FreeMonoid.lift (adjacent 3) (word 3 w) = w := Classical.choose_spec hw
    rw [hLift, MonoidHom.comp_apply, hChosen]
  let ι := MonoidAlgebra.lift Complex (H 3) (Equiv.Perm (Fin 4)) g
  have hProjector (d : Shape 4) (U : Std 4 d) :
      e 3 d U = ι (SeminormalTableauProjector 4 (by decide) d U) := by
    change Finsupp.sum (MonoidAlgebra.coeff (SeminormalTableauProjector 4 (by decide) d U))
      (fun w c => c • FreeMonoid.lift (reflection 3) (word 3 w)) = _
    simp only [ι, MonoidAlgebra.lift_apply, hWord]
  let poly : MvPolynomial (Fin 4) Complex →ₐ[Complex] H 3 :=
    DegenerateAffineHeckeAlgebra.polynomial Complex 4
  have hPoly (F : MvPolynomial (Fin 4) Complex) : poly F = eval 3 F :=
    SeminormalFailure.polynomial_apply 4 F
  have hX (j : Fin 4) : poly (MvPolynomial.X j) = dot 3 j :=
    DegenerateAffineHeckeAlgebra.polynomial_X Complex 4 j
  obtain ⟨⟨basis, hb⟩, dd, ρ, hdd, hdot, hreflection⟩ := CoinvariantModel
  let Z (j : Fin 4) : Module.End Complex CoinvariantModel.V :=
    LinearMap.mulLeft Complex (CoinvariantModel.q (MvPolynomial.X j))
  let A := Algebra.adjoin Complex (Set.range Z)
  have hImage (F : MvPolynomial (Fin 4) Complex) : ρ (eval 3 F) ∈ A := by
    rw [← hPoly]
    induction F using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      exact A.algebraMap_mem c
    | add p r hp hr =>
      rw [map_add, map_add]
      exact A.add_mem hp hr
    | mul_X p j hp =>
      rw [map_mul, map_mul, hX, hdot j]
      exact A.mul_mem hp (A.neg_mem (Algebra.subset_adjoin (Set.mem_range_self j)))
  have certificate :=
    SeminormalSeparatingCertificate T S R hT hS hR g hg basis dd ρ hb hdd hdot hreflection
  obtain ⟨_, _, _, _, _, _, hNonzero, hVanish⟩ := certificate
  have hNe (F : MvPolynomial (Fin 4) Complex) :
      e 3 tShape T * dot 3 0 * e 3 sShape S * dot 3 0 * e 3 rShape R ≠
        e 3 tShape T * eval 3 F * e 3 rShape R := by
    intro h
    simp only [hProjector] at h
    have hρ := congrArg (fun x => ρ x) h
    have hz := hVanish (ρ (eval 3 F)) (hImage F)
    apply hNonzero
    rw [hρ]
    simpa only [map_mul] using hz
  constructor
  · intro collapses
    obtain ⟨F, hF⟩ := collapses 3 tShape sShape rShape hTS hSR T S R
      (MvPolynomial.X 0) (MvPolynomial.X 0)
    exact hNe F (by simpa only [← hPoly, hX] using hF)
  · exact ⟨T, S, R, hT, hS, hR, hTS, hSR, hNe⟩)

#print axioms FailureForSeminormalIdempotents
