import Proofs.DegenerateAffineHeckePBW
import Proofs.TableauRowColumnStabilizers

set_option maxHeartbeats 2000000

namespace ParabolicSandwich
open DegenerateAffineHeckeAlgebra HeckePBW
open scoped BigOperators

noncomputable section

/- Ian Xiao, A parabolic obstruction to polynomial collapse between Young
   idempotents, §2, Theorem 1, step 1, equations (7)–(8).
   https://github.com/Alphabeta-Math/young-idempotent-polynomial-obstruction-lean/blob/main/english/young-idempotent-polynomial-obstruction.tex

   The registered DegenerateAffineHeckePBW supplier provides the subgroup
   straightening and the ordered polynomial evaluation. Its group map is
   DegenerateAffineHeckeAlgebra.permutation, whose adjacent images agree
   with the reviewed quotient generators. The registered tableau suppliers
   provide inverse labelings, standardness and the coordinate stabilizers.

   MathOverflow 469530, “Some further observations”, infers a reduction
   modulo the positive-degree symmetric ideal. Manuscript §4 exhibits
   (x₁ - 2*x₂ + x₃)/18 as the leading identity coefficient of the
   three-strand column–hook sandwich with x₁. Multiplication by the
   nonzero symmetric polynomial x₁ + x₂ + x₃ preserves nonvanishing by
   PBW. The factorization here takes place in the original algebra.
   https://mathoverflow.net/questions/469530
-/

abbrev H := DegenerateAffineHeckeAlgebra.Quotient Complex 4
abbrev P := MvPolynomial (Fin 4) Complex
abbrev W := Equiv.Perm (Fin 4)
abbrev g := permutation Complex 4
abbrev poly := polynomial Complex 4

def J : Subgroup W where
  carrier := {w | w 3 = 3}
  one_mem' := rfl
  mul_mem' := by
    intro u v hu hv
    change u 3 = 3 at hu
    change v 3 = 3 at hv
    change u (v 3) = 3
    rw [hv, hu]
  inv_mem' := by
    intro u hu
    change u 3 = 3 at hu
    change u.symm 3 = 3
    exact (congrArg u.symm hu.symm).trans (u.symm_apply_apply 3)

def parabolicPerms : Finset W := Finset.univ.filter (fun w : W => w 3 = 3)

theorem mem_parabolicPerms (w : W) : w ∈ parabolicPerms ↔ w ∈ J := by
  simp only [parabolicPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

def permSign (w : W) : Complex := ((Equiv.Perm.sign w : Int) : Complex)
def A : H := ∑ w ∈ parabolicPerms, permSign w • g w
def B : H := ∑ w ∈ parabolicPerms, g w

theorem mul_B {u : W} (hu : u ∈ J) : g u * B = B := by
  unfold B
  simp only [Finset.mul_sum, ← map_mul]
  refine Finset.sum_bij' (fun w _ => u * w) (fun w _ => u⁻¹ * w) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    exact (mem_parabolicPerms _).2 (J.mul_mem hu ((mem_parabolicPerms w).1 hw))
  · intro w hw
    exact (mem_parabolicPerms _).2 (J.mul_mem (J.inv_mem hu) ((mem_parabolicPerms w).1 hw))
  · intro w _
    exact inv_mul_cancel_left u w
  · intro w _
    exact mul_inv_cancel_left u w
  · intros
    rfl

private def parabolicWords : List (List (Fin 3)) :=
  [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]]

private theorem parabolicWord (w : W) (hw : w ∈ J) :
    ∃ v : List (Fin 3), wordPerm 4 v = w ∧ ∀ i ∈ v, adj 4 i ∈ J := by
  have h : ∀ u : W, u 3 = 3 → u ∈ parabolicWords.map (wordPerm 4) := by decide
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (h w hw)
  refine ⟨v, rfl, ?_⟩
  have indices : ∀ v ∈ parabolicWords, ∀ i ∈ v, adj 4 i ∈ J := by
    change ∀ v ∈ parabolicWords, ∀ i ∈ v, adj 4 i 3 = 3
    decide
  exact indices v hv

theorem poly_monomial_coeff (a : Fin 4 →₀ Nat) (c : Complex) :
    poly (MvPolynomial.monomial a c) = c • ordered Complex 4 a := by
  have h : MvPolynomial.monomial a c =
      MvPolynomial.C c * MvPolynomial.monomial a (1 : Complex) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h, map_mul]
  change poly (algebraMap Complex P c) * _ = _
  rw [AlgHom.commutes, ← Algebra.smul_def, polynomial_monomial]

theorem poly_coeff_sum (F : P) :
    poly F = ∑ a ∈ F.support, F.coeff a • ordered Complex 4 a := by
  calc
    poly F = poly (∑ a ∈ F.support, MvPolynomial.monomial a (F.coeff a)) :=
      congrArg poly (MvPolynomial.support_sum_monomial_coeff F).symm
    _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl (fun a _ => poly_monomial_coeff a _)

private def dotList (a : Fin 4 → Nat) : List (Fin 4) :=
  List.replicate (a 0) 0 ++ List.replicate (a 1) 1 ++
    List.replicate (a 2) 2 ++ List.replicate (a 3) 3

private theorem dotList_ordered (a : Fin 4 → Nat) :
    dotWord Complex 4 (dotList a) = ordered Complex 4 a := by
  simp only [dotList, dotWord, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, ordered, List.ofFn_succ, List.prod_cons, List.ofFn_zero,
    List.prod_nil, mul_one]
  simp only [mul_assoc]
  rfl

private theorem perm_mul_dotWord_mem (w : W) (hw : w ∈ J) (l : List (Fin 4)) :
    g w * dotWord Complex 4 l ∈ wordSpan Complex 4 J l.length := by
  obtain ⟨v, rfl, hv⟩ := parabolicWord w hw
  clear hw
  have h (l' : List (Fin 4)) (hl : l'.length ≤ l.length) :
      g (wordPerm 4 v) * (dotWord Complex 4 l' * g 1) ∈ wordSpan Complex 4 J l.length := by
    have hbase := mem_wordSpan Complex 4 J l.length l' 1 hl J.one_mem
    induction v with
    | nil => simpa [wordPerm] using hbase
    | cons i v ih =>
      have hi := hv i (List.mem_cons_self ..)
      have htail := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))
      change g (adj 4 i * wordPerm 4 v) * _ ∈ _
      rw [map_mul, mul_assoc, permutation_adj]
      exact reflection_mul_mem_wordSpan Complex 4 J l.length i hi htail
  simpa only [map_one, mul_one] using h l le_rfl

/- Manuscript §2, Theorem 1, step 1, equation (8).
   The PBW supplier's subgroup straightening keeps every group index of A F
   in J. We apply right absorption by B to each supported term immediately.
   This gives the polynomial directly and avoids a separate comparison of
   the equal group coefficients of the already multiplied expression A F B. -/
theorem factorization (F : P) : ∃ DF : P, A * poly F * B = poly DF * B := by
  let product : H →ₗ[Complex] H := LinearMap.mulRight Complex B
  let N := LinearMap.range (product.comp poly.toLinearMap)
  have absorb (m : Nat) : wordSpan Complex 4 J m ≤ N.comap product := by
    apply (wordSpan_le_orderedSpan Complex 4 J m).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨a, w, _, hw, rfl⟩
    change ∃ p : P, poly p * B = (ordered Complex 4 a * g w) * B
    exact ⟨mono Complex 4 a, by rw [polynomial_ordered, mul_assoc, mul_B hw]⟩
  have hperm (w : W) (hw : w ∈ J) : g w * poly F * B ∈ N := by
    rw [poly_coeff_sum, Finset.mul_sum, Finset.sum_mul]
    apply N.sum_mem
    intro a _
    rw [mul_smul_comm, smul_mul_assoc]
    apply N.smul_mem
    have h := perm_mul_dotWord_mem w hw (dotList a)
    rw [dotList_ordered] at h
    exact absorb _ h
  have h : A * poly F * B ∈ N := by
    unfold A
    rw [Finset.sum_mul, Finset.sum_mul]
    apply N.sum_mem
    intro w hw
    simp only [smul_mul_assoc]
    exact N.smul_mem _ (hperm w ((mem_parabolicPerms w).1 hw))
  change ∃ p : P, poly p * B = A * poly F * B at h
  exact h.elim fun p hp => ⟨p, hp.symm⟩

end
end ParabolicSandwich

namespace ParabolicSandwich
open scoped BigOperators
noncomputable section

abbrev Shape := { μ : YoungDiagram // YoungDiagram.card μ = 4 }
abbrev Cells (shape : Shape) := { c : Nat × Nat // c ∈ shape.1.cells }

def shapeT : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), by decide⟩
def shapeS : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), by decide⟩
def shapeR : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), by decide⟩

abbrev cellsT : Fin 4 → Nat × Nat := ![(0, 0), (1, 0), (2, 0), (0, 1)]
abbrev cellsS : Fin 4 → Nat × Nat := ![(0, 0), (0, 1), (1, 0), (1, 1)]
abbrev cellsR : Fin 4 → Nat × Nat := ![(0, 0), (0, 1), (0, 2), (1, 0)]

def cell (shape : Shape) (U : StandardYoungTableau.1 4 shape) (i : Fin 4) :
    Nat × Nat := (U.symm i).val

def tableau (shape : Shape) (c : Fin 4 → Nat × Nat)
    (hc : ∀ i, c i ∈ shape.1.cells) (hi : Function.Injective c) :
    StandardYoungTableau.1 4 shape :=
  (Equiv.ofBijective (fun i => (⟨c i, hc i⟩ : Cells shape))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => hi (congrArg Subtype.val h),
        by rw [Fintype.card_fin, Fintype.card_coe]; exact shape.2.symm⟩)).symm

def T : StandardYoungTableau.1 4 shapeT :=
  tableau shapeT cellsT (by decide) (by decide)
def S : StandardYoungTableau.1 4 shapeS :=
  tableau shapeS cellsS (by decide) (by decide)
def R : StandardYoungTableau.1 4 shapeR :=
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

theorem standard_T : StandardYoungTableau.2.1 4 shapeT T :=
  standard_of_cells shapeT T cellsT rfl (by decide) (by decide)
theorem standard_S : StandardYoungTableau.2.1 4 shapeS S :=
  standard_of_cells shapeS S cellsS rfl (by decide) (by decide)
theorem standard_R : StandardYoungTableau.2.1 4 shapeR R :=
  standard_of_cells shapeR R cellsR rfl (by decide) (by decide)

def hookProduct (shape : Shape) : Nat :=
  ∏ c ∈ shape.1.cells, (1 + (shape.1.rowLen c.1 - (c.2 + 1)) +
    (shape.1.colLen c.2 - (c.1 + 1)))

theorem hooks_T : hookProduct shapeT = 8 := by
  simp only [hookProduct, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide
theorem hooks_S : hookProduct shapeS = 12 := by
  simp only [hookProduct, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide
theorem hooks_R : hookProduct shapeR = 8 := by
  simp only [hookProduct, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
  decide

def rowPerms (shape : Shape) (U : StandardYoungTableau.1 4 shape) : Finset W :=
  @Finset.filter W (fun w => w ∈ (TableauRowColumnStabilizers 4 shape U).2.2.1)
    (Classical.decPred _) Finset.univ

def colPerms (shape : Shape) (U : StandardYoungTableau.1 4 shape) : Finset W :=
  @Finset.filter W (fun w => w ∈ (TableauRowColumnStabilizers 4 shape U).2.2.2.1)
    (Classical.decPred _) Finset.univ

def rc (shape : Shape) (U : StandardYoungTableau.1 4 shape) : H :=
  ((hookProduct shape : Complex)⁻¹) •
    ((∑ w ∈ rowPerms shape U, g w) * (∑ w ∈ colPerms shape U, permSign w • g w))

-- The checked stabilizer definition gives coordinate preservation on the
-- inverse labeling. Keep the filters symbolic until this membership step.
private theorem mem_rowPerms (shape : Shape) (U : StandardYoungTableau.1 4 shape) (w : W) :
    w ∈ rowPerms shape U ↔ ∀ i, (cell shape U (w i)).1 = (cell shape U i).1 := by
  simp only [rowPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i
    exact congrArg Fin.val (h i)
  · intro h i
    exact Fin.ext (h i)

private theorem mem_colPerms (shape : Shape) (U : StandardYoungTableau.1 4 shape) (w : W) :
    w ∈ colPerms shape U ↔ ∀ i, (cell shape U (w i)).2 = (cell shape U i).2 := by
  simp only [colPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i
    exact congrArg Fin.val (h i)
  · intro h i
    exact Fin.ext (h i)

abbrev t : W := Equiv.swap 0 3
abbrev r01 : W := Equiv.swap 0 1
abbrev r23 : W := Equiv.swap 2 3
abbrev c02 : W := Equiv.swap 0 2
abbrev c13 : W := Equiv.swap 1 3

private def quad (u v : W) : Finset W := {1, u, v, u * v}

private theorem rows_T : rowPerms shapeT T = {1, t} := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsT (w i)).1 = (cellsT i).1) ↔ w ∈ ({1, t} : Finset W)
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsT (w i)).1 = (cellsT i).1) ↔
    w ∈ ({1, t} : Finset W)) w

private theorem cols_T : colPerms shapeT T = parabolicPerms := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsT (w i)).2 = (cellsT i).2) ↔ w ∈ parabolicPerms
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsT (w i)).2 = (cellsT i).2) ↔
    w ∈ parabolicPerms) w

private theorem rows_R : rowPerms shapeR R = parabolicPerms := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsR (w i)).1 = (cellsR i).1) ↔ w ∈ parabolicPerms
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsR (w i)).1 = (cellsR i).1) ↔
    w ∈ parabolicPerms) w

private theorem cols_R : colPerms shapeR R = {1, t} := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsR (w i)).2 = (cellsR i).2) ↔ w ∈ ({1, t} : Finset W)
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsR (w i)).2 = (cellsR i).2) ↔
    w ∈ ({1, t} : Finset W)) w

private theorem rows_S : rowPerms shapeS S = quad r01 r23 := by
  ext w
  rw [mem_rowPerms]
  change (∀ i : Fin 4, (cellsS (w i)).1 = (cellsS i).1) ↔ w ∈ quad r01 r23
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsS (w i)).1 = (cellsS i).1) ↔
    w ∈ quad r01 r23) w

private theorem cols_S : colPerms shapeS S = quad c02 c13 := by
  ext w
  rw [mem_colPerms]
  change (∀ i : Fin 4, (cellsS (w i)).2 = (cellsS i).2) ↔ w ∈ quad c02 c13
  exact (by decide : ∀ w : W, (∀ i : Fin 4, (cellsS (w i)).2 = (cellsS i).2) ↔
    w ∈ quad c02 c13) w

private theorem sum_quad {M : Type*} [AddCommMonoid M] (f : W → M) (u v : W)
    (h₁ : 1 ∉ ({u, v, u * v} : Finset W))
    (hu : u ∉ ({v, u * v} : Finset W)) (hv : v ≠ u * v) :
    ∑ w ∈ quad u v, f w = f 1 + f u + f v + f (u * v) := by
  rw [quad, Finset.sum_insert h₁, Finset.sum_insert hu, Finset.sum_pair hv]
  simp only [add_assoc]

private theorem permSign_one : permSign 1 = 1 := by simp [permSign]
private theorem permSign_swap {i j : Fin 4} (h : i ≠ j) : permSign (Equiv.swap i j) = -1 := by
  simp [permSign, Equiv.Perm.sign_swap h]

private theorem permSign_mul (u v : W) : permSign (u * v) = permSign u * permSign v := by
  simp [permSign, Equiv.Perm.sign_mul]

-- Manuscript §2, Theorem 1, step 1, equation (7).
theorem rc_T : rc shapeT T = ((8 : Complex)⁻¹) • ((1 + g t) * A) := by
  rw [rc, hooks_T, rows_T, cols_T, A, Finset.sum_pair (by decide : (1 : W) ≠ t), map_one]
  rfl

theorem rc_R : rc shapeR R = ((8 : Complex)⁻¹) • (B * (1 - g t)) := by
  rw [rc, hooks_R, rows_R, cols_R, B, Finset.sum_pair (by decide : (1 : W) ≠ t),
    permSign_one, permSign_swap (by decide : (0 : Fin 4) ≠ 3), map_one, one_smul, neg_one_smul,
    sub_eq_add_neg]
  rfl

theorem rc_S : rc shapeS S = ((12 : Complex)⁻¹) •
    ((1 + g r01) * (1 + g r23) * (1 - g c02) * (1 - g c13)) := by
  have rows : ∑ w ∈ quad r01 r23, g w = (1 + g r01) * (1 + g r23) := by
    rw [sum_quad _ _ _ (by decide) (by decide) (by decide), map_one, map_mul]
    simp only [add_mul, mul_add, mul_one, one_mul]
    abel
  have cols : ∑ w ∈ quad c02 c13, permSign w • g w = (1 - g c02) * (1 - g c13) := by
    rw [sum_quad _ _ _ (by decide) (by decide) (by decide), permSign_one, permSign_mul,
      permSign_swap (by decide : (0 : Fin 4) ≠ 2), permSign_swap (by decide : (1 : Fin 4) ≠ 3),
      map_one, map_mul]
    simp only [neg_mul_neg, one_mul, one_smul, neg_one_smul, sub_mul, mul_sub, mul_one]
    abel
  rw [rc, hooks_S, rows_S, cols_S, rows, cols]
  simp only [mul_assoc]
  rfl

end
end ParabolicSandwich

theorem ParabolicSandwichFactorization : (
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
) :=
(by
  intro D H x s eval Shape shapeT shapeS shapeR cell hookProduct W
  refine ⟨ParabolicSandwich.g, ?_, ?_⟩
  · intro i
    exact DegenerateAffineHeckeAlgebra.permutation_adjacent Complex 4 i
  · intro sign J t A B rc
    constructor
    · exact ⟨ParabolicSandwich.T, ParabolicSandwich.S, ParabolicSandwich.R,
        ParabolicSandwich.standard_T, ParabolicSandwich.standard_S, ParabolicSandwich.standard_R,
        rfl, rfl, rfl, ParabolicSandwich.hooks_T, ParabolicSandwich.hooks_S,
        ParabolicSandwich.hooks_R, ParabolicSandwich.rc_T, ParabolicSandwich.rc_S,
        ParabolicSandwich.rc_R⟩
    · have heval : eval = ParabolicSandwich.poly := by
        funext F
        exact (ParabolicSandwich.poly_coeff_sum F).symm
      rw [heval]
      exact ParabolicSandwich.factorization)
