import Finish
import Orthogonal

theorem FailureOfSymmetricIdealReduction : (
let G := fun n : Nat => Sum (Fin n) (Fin (n - 1))
let presentation := _root_.DegenerateAffineHeckeAlgebra.{0}
let H := fun n : Nat => RingCon.Quotient (TwoSidedIdeal.ringCon (presentation n).1)
let x := fun (n : Nat) (i : Fin n) =>
  (presentation n).2.1 (FreeAlgebra.ι Complex (Sum.inl i : G n))
let s := fun (n : Nat) (i : Fin (n - 1)) =>
  (presentation n).2.1 (FreeAlgebra.ι Complex (Sum.inr i : G n))
let lo := fun (n : Nat) (i : Fin (n - 1)) =>
  (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
let hi := fun (n : Nat) (i : Fin (n - 1)) =>
  (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n)
let P := fun n : Nat => MvPolynomial (Fin n) Complex
let W := fun n : Nat => Equiv.Perm (Fin n)
let Shape := fun n : Nat => { μ : YoungDiagram // YoungDiagram.card μ = n }
let Tab := fun (n : Nat) (shape : Shape n) => _root_.StandardYoungTableau.1 n shape
let cellAt := fun (n : Nat) (shape : Shape n) (U : Tab n shape) (i : Fin n) =>
  Subtype.val (Equiv.symm U i)
let hookProduct := fun (n : Nat) (shape : Shape n) =>
  Finset.prod (YoungDiagram.cells shape.val) fun c =>
    1 + (YoungDiagram.rowLen shape.val c.1 - (c.2 + 1)) +
      (YoungDiagram.colLen shape.val c.2 - (c.1 + 1))
∃ (dot : (n : Nat) → AlgHom Complex (P n) (H n))
    (groupImage : (n : Nat) → MonoidHom (W n) (H n)),
  (∀ (n : Nat) (i : Fin n), dot n (MvPolynomial.X i) = x n i) ∧
  (∀ (n : Nat) (i : Fin (n - 1)), groupImage n (Equiv.swap (lo n i) (hi n i)) = s n i) ∧
  let rc := fun (n : Nat) (shape : Shape n) (U : Tab n shape) =>
    let stabilizers := _root_.TableauRowColumnStabilizers n shape U
    let rows := stabilizers.2.2.1
    let cols := stabilizers.2.2.2.1
    let rowPerms := @Finset.filter (W n) (fun w => w ∈ rows) (Classical.decPred _) Finset.univ
    let colPerms := @Finset.filter (W n) (fun w => w ∈ cols) (Classical.decPred _) Finset.univ
    ((hookProduct n shape : Complex)⁻¹) •
      (Finset.sum rowPerms (fun w => groupImage n w) *
        Finset.sum colPerms (fun w => ((Equiv.Perm.sign w : Int) : Complex) • groupImage n w))
  (∀ (n : Nat) (shapeT shapeS : Shape n) (T : Tab n shapeT) (S : Tab n shapeS),
    _root_.StandardYoungTableau.2.1 n shapeT T →
    _root_.StandardYoungTableau.2.1 n shapeS S →
    shapeT ≠ shapeS →
    ∀ f : P n, MvPolynomial.IsSymmetric f →
      let eT := rc n shapeT T
      let eS := rc n shapeS S
      eT * dot n f * eS = dot n f * eT * eS ∧
      dot n f * eT * eS = 0 ∧
      ∀ g : P n, eT * dot n (f * g) * eS = dot n f * (eT * dot n g * eS)) ∧
  let column : Shape 3 := ⟨YoungDiagram.ofRowLens [1, 1, 1] (by decide), by decide⟩
  let hook : Shape 3 := ⟨YoungDiagram.ofRowLens [2, 1] (by decide), by decide⟩
  let row : Shape 3 := ⟨YoungDiagram.ofRowLens [3] (by decide), by decide⟩
  let prefixSum := fun (shape : Shape 3) (k : Nat) =>
    Finset.sum (Finset.range k) (YoungDiagram.rowLen shape.val)
  let strict := fun a b : Shape 3 => a ≠ b ∧ ∀ k : Nat, prefixSum a k ≤ prefixSum b k
  let cover := fun a b : Shape 3 => strict a b ∧ ¬ ∃ c : Shape 3, strict a c ∧ strict c b
  cover column hook ∧ cover hook row ∧
  ∃ (T : Tab 3 column) (S : Tab 3 hook) (R : Tab 3 row)
    (b : Module.Basis ((Fin 3 → Nat) × W 3) Complex (H 3)),
    _root_.StandardYoungTableau.2.1 3 column T ∧
    _root_.StandardYoungTableau.2.1 3 hook S ∧
    _root_.StandardYoungTableau.2.1 3 row R ∧
    cellAt 3 column T = ![(0, 0), (1, 0), (2, 0)] ∧
    cellAt 3 hook S = ![(0, 0), (0, 1), (1, 0)] ∧
    cellAt 3 row R = ![(0, 0), (0, 1), (0, 2)] ∧
    (∀ (a : Fin 3 → Nat) (w : W 3),
      b (a, w) =
        List.prod (List.ofFn (fun i : Fin 3 => x 3 i ^ a i)) * groupImage 3 w) ∧
    let eT := rc 3 column T
    let eS := rc 3 hook S
    let g : P 3 := MvPolynomial.X 0
    let f : P 3 := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
    let corner := eT * dot 3 g * eS
    let leadCoeff : P 3 :=
      (18 : Complex)⁻¹ • (MvPolynomial.X 0 - 2 * MvPolynomial.X 1 + MvPolynomial.X 2)
    let positiveSymmetricIdeal : Ideal (P 3) :=
      Ideal.span {p | MvPolynomial.IsSymmetric p ∧ MvPolynomial.constantCoeff p = 0}
    (∀ (a : Fin 3 →₀ Nat) (w : W 3), 1 < Finsupp.degree a →
      Module.Basis.repr b corner (Finsupp.equivFunOnFinite a, w) = 0) ∧
    (∀ a : Fin 3 →₀ Nat, Finsupp.degree a = 1 →
      Module.Basis.repr b corner (Finsupp.equivFunOnFinite a, 1) =
        AddMonoidAlgebra.coeff leadCoeff a) ∧
    leadCoeff ≠ 0 ∧
    MvPolynomial.IsSymmetric f ∧
    dot 3 f ≠ 0 ∧
    (∀ h : H 3, dot 3 f * h = h * dot 3 f) ∧
    f * g ∈ positiveSymmetricIdeal ∧
    eT * dot 3 (f * g) * eS = dot 3 f * corner ∧
    dot 3 f * corner ≠ 0
) :=
(open SymIdealProof in
by
  -- Manuscript §4, “Symmetric polynomials versus their ideal,” p. 8.
  -- In “Some further observations” of MO469530, the source says “so it
  -- suffices to consider P(x) in (polynomials) mod (positive degree
  -- symmetric polynomials)”.
  -- The degree-one identity coefficient (x₁ - 2*x₂ + x₃)/18 and the
  -- nonzero central multiplier x₁+x₂+x₃ disprove that reduction in the
  -- original algebra. The generator signs are those of (1), and the
  -- projectors are the normalized row-column formula (3).
  -- The registered PBW basis and crossing bound give the symbol.
  -- TableauRowColumnStabilizers identifies the coordinate filters, and
  -- DominanceOnPartitions supplies antisymmetry and prefix saturation.
  -- https://mathoverflow.net/questions/469530
  refine ⟨D, G, ?_, ?_, ?_⟩
  · exact DegenerateAffineHeckeAlgebra.polynomial_X Complex
  · exact DegenerateAffineHeckeAlgebra.permutation_adjacent Complex
  · constructor
    · intro n d e T S _ _ hne f hf
      change rc T * D n f * rc S = D n f * rc T * rc S ∧
        D n f * rc T * rc S = 0 ∧
        ∀ g, rc T * D n (f * g) * rc S = D n f * (rc T * D n g * rc S)
      refine ⟨by rw [symmetric_central hf (rc T)], ?_, ?_⟩
      · rw [mul_assoc, distinct_rc_zero T S hne, mul_zero]
      · intro g
        rw [map_mul, ← mul_assoc (rc T), ← symmetric_central hf (rc T)]
        simp only [mul_assoc]
    · refine ⟨column_hook_cover, hook_row_cover, columnT, hookT, rowT, B 3,
        column_standard, hook_standard, row_standard, rfl, rfl, rfl, ?_, ?_, ?_,
        lead_ne_zero, symmetricSum_symmetric, ?_, symmetric_central symmetricSum_symmetric,
        symmetricSum_mul_mem, ?_, dot_mul_ne_zero symmetricSum_ne_zero corner_ne_zero⟩
      · intro a w
        exact HeckePBW.basis_apply Complex 3 (a, w)
      · intro a w ha
        exact corner_gt_one ha w
      · intro a ha
        exact corner_identity ha
      · intro h
        change D 3 symmetricSum = 0 at h
        exact symmetricSum_ne_zero ((HeckePBW.polynomial_injective Complex 3)
          (h.trans (map_zero (D 3)).symm))
      · have h := symmetric_central symmetricSum_symmetric (rc columnT)
        change rc columnT * D 3 (symmetricSum * MvPolynomial.X 0) * rc hookT =
          D 3 symmetricSum * threeCorner
        rw [map_mul, ← mul_assoc (rc columnT), ← h]
        simp only [threeCorner, mul_assoc]
)

#print axioms FailureOfSymmetricIdealReduction
