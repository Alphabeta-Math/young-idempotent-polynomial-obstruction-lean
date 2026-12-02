import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations

noncomputable def DegenerateAffineHeckeAlgebra :
  (∀ d : Nat,
    let G := Sum (Fin d) (Fin (d - 1))
    let F := FreeAlgebra Complex G
    Sigma fun I : TwoSidedIdeal F =>
      Prod (AlgHom Complex F (RingCon.Quotient (TwoSidedIdeal.ringCon I)))
        (Prod (Module.Basis (FreeMonoid G) Complex F)
          (∀ (A : Type*) [Semiring A] [Algebra Complex A] (f : G → A),
            Unique { φ : AlgHom Complex F A //
              ∀ g : G, φ (FreeAlgebra.ι Complex g) = f g }))) :=
  (fun d =>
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

private abbrev HeckeCarrier (d : Nat) :=
  RingCon.Quotient (TwoSidedIdeal.ringCon (DegenerateAffineHeckeAlgebra.{0} d).1)

noncomputable example (d : Nat) : Ring (HeckeCarrier d) := inferInstance
noncomputable example (d : Nat) : Algebra Complex (HeckeCarrier d) := inferInstance
noncomputable example (d : Nat) :
    AlgHom Complex (FreeAlgebra Complex (Sum (Fin d) (Fin (d - 1)))) (HeckeCarrier d) :=
  (DegenerateAffineHeckeAlgebra.{0} d).2.1

#print axioms DegenerateAffineHeckeAlgebra
