import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.MvPolynomial.Homogeneous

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

def ReviewedPBW : Prop :=
  ∀ (K : Type*) [Field K] (d : Nat),
    let G := Sum (Fin d) (Fin (d - 1))
    let A := FreeAlgebra K G
    let x : Fin d → A := fun i => FreeAlgebra.ι K (Sum.inl i : G)
    let s : Fin (d - 1) → A := fun i => FreeAlgebra.ι K (Sum.inr i : G)
    let lo : Fin (d - 1) → Fin d :=
      fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩
    let hi : Fin (d - 1) → Fin d :=
      fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    let relators : Set A :=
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
    let H := RingCon.Quotient (TwoSidedIdeal.ringCon I)
    let q := RingCon.mkₐ K (TwoSidedIdeal.ringCon I)
    ∃ groupImage : MonoidHom (Equiv.Perm (Fin d)) H,
      (∀ i : Fin (d - 1), groupImage (Equiv.swap (lo i) (hi i)) = q (s i)) ∧
      ∃ b : Module.Basis ((Fin d → Nat) × Equiv.Perm (Fin d)) K H,
        ∀ (a : Fin d → Nat) (w : Equiv.Perm (Fin d)),
          b (a, w) = List.prod (List.ofFn (fun i => q (x i) ^ a i)) * groupImage w

example (h : ReviewedPBW.{0}) :
  let presentation := DegenerateAffineHeckeAlgebra.{0} 3
  let H := RingCon.Quotient (TwoSidedIdeal.ringCon presentation.1)
  let q := presentation.2.1
  let x : Fin 3 → H := fun i => q (FreeAlgebra.ι Complex (Sum.inl i))
  let s : Fin (3 - 1) → H := fun i => q (FreeAlgebra.ι Complex (Sum.inr i))
  let lo : Fin (3 - 1) → Fin 3 :=
    fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩
  let hi : Fin (3 - 1) → Fin 3 :=
    fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  ∃ groupImage : MonoidHom (Equiv.Perm (Fin 3)) H,
    (∀ i : Fin (3 - 1), groupImage (Equiv.swap (lo i) (hi i)) = s i) ∧
    ∃ b : Module.Basis ((Fin 3 → Nat) × Equiv.Perm (Fin 3)) Complex H,
      (∀ (a : Fin 3 → Nat) (w : Equiv.Perm (Fin 3)),
        b (a, w) = List.prod (List.ofFn (fun i => x i ^ a i)) * groupImage w) :=
  h Complex 3
