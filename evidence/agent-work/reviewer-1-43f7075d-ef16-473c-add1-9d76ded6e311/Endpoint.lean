import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Logic.Equiv.Fin.Basic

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

noncomputable def ReviewedCoinvariantModel : Prop :=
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
  let D := DegenerateAffineHeckeAlgebra.{0} 4
  let H := RingCon.Quotient (TwoSidedIdeal.ringCon D.1)
  let x : Fin 4 → H :=
    fun j => D.2.1 (FreeAlgebra.ι Complex (Sum.inl j : Sum (Fin 4) (Fin 3)))
  let s : Fin 3 → H :=
    fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
  let σ : Fin 3 → AlgHom Complex P P :=
    fun i => MvPolynomial.rename (Equiv.swap (Fin.castSucc i) (Fin.succ i))
  (∃ B : Module.Basis (Fin 24) Complex V, ∀ k : Fin 24,
    let (a, b, c) := exponents k
    B k = q (z 1 ^ a.val * z 2 ^ b.val * z 3 ^ c.val)) ∧
    ∃ (dd : Fin 3 → Module.End Complex P) (ρ : AlgHom Complex H (Module.End Complex V)),
      (∀ (i : Fin 3) (f : P),
        (z (Fin.castSucc i) - z (Fin.succ i)) * dd i f = f - σ i f) ∧
      (∀ j : Fin 4, ρ (x j) = -LinearMap.mulLeft Complex (q (z j))) ∧
      (∀ (i : Fin 3) (f : P), ρ (s i) (q f) = q (σ i f + dd i f))
