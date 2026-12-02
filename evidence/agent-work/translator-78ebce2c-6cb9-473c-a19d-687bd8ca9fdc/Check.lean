import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic

def SymmetricGroupCoxeterPresentation : Prop :=
  ∀ n : Nat,
    let s : Fin (n - 1) → FreeGroup (Fin (n - 1)) := FreeGroup.of
    let rels : Set (FreeGroup (Fin (n - 1))) :=
      {r |
        (∃ i : Fin (n - 1), r = s i ^ 2) ∨
        (∃ i j : Fin (n - 1), j.val = i.val + 1 ∧
          r = (s i * s j * s i) * (s j * s i * s j)⁻¹) ∨
        (∃ i j : Fin (n - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
          r = (s i * s j) * (s j * s i)⁻¹)}
    ∃ e : MulEquiv (PresentedGroup rels) (Equiv.Perm (Fin n)),
      ∀ i : Fin (n - 1),
        e (PresentedGroup.of (rels := rels) i) =
          Equiv.swap
            (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
            (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n)
