import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Adjoin.Basic

abbrev EndpointCheck : Prop :=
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
