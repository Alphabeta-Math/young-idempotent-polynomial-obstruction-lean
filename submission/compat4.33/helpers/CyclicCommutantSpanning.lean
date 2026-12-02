import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/- Compatibility extraction of the checked native CyclicCommutantSpanning.
   The theorem type and proof body are byte-identical to the native module.
   Only the Complex import path and numeric option scope are adapted for the official
   Lean 4.33.1 / Mathlib 0df444a compatibility package.
   This module grants no native workflow proof credit. -/

set_option maxHeartbeats 2000000 in
theorem CyclicCommutantSpanning : (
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
) :=
(by
  intro V _ _ v Z hZ
  dsimp only
  intro hcyclic P hP
  let M : Fin 2 × Fin 3 × Fin 4 → Module.End Complex V := fun a =>
    Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val
  change ∀ a, M a (v (0, 0, 0)) = v a at hcyclic
  change ∃ c : Fin 2 × Fin 3 × Fin 4 → Complex,
    P = Finset.sum Finset.univ (fun a => c a • M a)
  have hMZ (a) (i) : Commute (M a) (Z i) := by
    dsimp only [M]
    exact (((hZ 1 i).pow_left _).mul_left ((hZ 2 i).pow_left _)).mul_left
      ((hZ 3 i).pow_left _)
  -- The reviewed endpoint expresses polynomial operators by the generated
  -- subalgebra. Adjoin induction extends generator commutation to every P.
  have hMP (a) : Commute (M a) P :=
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute hP (by
      rintro _ ⟨i, rfl⟩
      exact hMZ a i)
  have hMM (a b) : Commute (M a) (M b) := by
    dsimp only [M]
    exact (((hMZ a 1).pow_right _).mul_right ((hMZ a 2).pow_right _)).mul_right
      ((hMZ a 3).pow_right _)
  -- Lemma 3 expands P v₀ and uses the cyclic hypothesis on each basis vector.
  let c : Fin 2 × Fin 3 × Fin 4 → Complex := fun a => v.repr (P (v (0, 0, 0))) a
  have hcoeff : Finset.sum Finset.univ (fun a => c a • v a) = P (v (0, 0, 0)) :=
    v.sum_repr _
  refine ⟨c, v.ext ?_⟩
  intro b
  have hPb : P (v b) = M b (P (v (0, 0, 0))) := by
    rw [← hcyclic b]
    exact DFunLike.congr_fun (hMP b).eq.symm _
  have hMb (a) : M b (v a) = M a (v b) := by
    rw [← hcyclic a, ← hcyclic b]
    exact DFunLike.congr_fun (hMM b a).eq _
  calc
    P (v b) = M b (P (v (0, 0, 0))) := hPb
    _ = M b (Finset.sum Finset.univ (fun a => c a • v a)) :=
      congrArg (M b) hcoeff.symm
    _ = Finset.sum Finset.univ (fun a => c a • M a (v b)) := by
      simp only [map_sum, map_smul, hMb]
    _ = (Finset.sum Finset.univ (fun a => c a • M a)) (v b) := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply])
