import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Basic

def reviewedEndpoint : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module Complex V]
      (v : Module.Basis (Fin 2 × Fin 3 × Fin 4) Complex V)
      (Z : Fin 4 → Module.End Complex V),
    (∀ i j, Commute (Z i) (Z j)) →
    let M : Fin 2 × Fin 3 × Fin 4 → Module.End Complex V := fun a =>
      Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val
    (∀ a, M a (v (0, 0, 0)) = v a) →
    ∀ P ∈ Algebra.adjoin Complex (Set.range Z),
      ∃ c : Fin 2 × Fin 3 × Fin 4 → Complex,
        P = Finset.sum Finset.univ (fun a => c a • M a)

example : ([(1 : Fin 4).val, (2 : Fin 4).val, (3 : Fin 4).val]) = [1, 2, 3] := rfl
example : ((0 : Fin 2).val, (0 : Fin 3).val, (0 : Fin 4).val) = (0, 0, 0) := rfl
