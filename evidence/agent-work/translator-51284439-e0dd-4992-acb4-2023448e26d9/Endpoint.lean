import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.GroupTheory.Perm.Basic

def DegenerateAffineHeckePBW : Prop :=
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
