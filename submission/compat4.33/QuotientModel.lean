import StatementCandidate
import MatrixObstruction
import Mathlib.RingTheory.Congruence.Hom

namespace CompatQuotientModel
noncomputable section
open OMA.S_mo_469530 CompatFiniteModel CompatMatrixObstruction

abbrev transfer := CompatMatrixObstruction.transfer

def assign : Generators 4 → CompatMatrixObstruction.E :=
  Sum.elim (fun j => transfer (-dotMatrix j)) (fun i => transfer (reflectionMatrix i))

def freeModel : Free 4 →ₐ[Complex] CompatMatrixObstruction.E := FreeAlgebra.lift Complex assign

theorem freeModel_dot (j : Fin 4) : freeModel (freeDot j) = transfer (-dotMatrix j) :=
  FreeAlgebra.lift_ι_apply assign (Sum.inl j)

theorem freeModel_reflection (i : Fin 3) :
    freeModel (freeReflection i) = transfer (reflectionMatrix i) :=
  FreeAlgebra.lift_ι_apply assign (Sum.inr i)

theorem source_lo (i : Fin 3) : OMA.S_mo_469530.lo (n := 4) i = CompatFiniteModel.lo i := by
  apply Fin.ext
  rfl

theorem source_hi (i : Fin 3) : OMA.S_mo_469530.hi (n := 4) i = CompatFiniteModel.hi i := by
  apply Fin.ext
  rfl

theorem freeModel_relator (r : Free 4) (h : r ∈ relators 4) : freeModel r = 0 := by
  rcases h with ⟨i, j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
    ⟨i, j, hlo, hhi, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
  all_goals
    simp only [map_sub, map_mul, map_pow, map_one, freeModel_dot, freeModel_reflection, sub_eq_zero]
  · have h : (-dotMatrix i) * (-dotMatrix j) = (-dotMatrix j) * (-dotMatrix i) := by
      simpa only [neg_mul_neg] using dot_commute_check i j
    simpa only [map_mul] using congrArg transfer h
  · simpa only [map_pow, map_one] using congrArg transfer (reflection_square_check i)
  · simpa only [map_mul] using congrArg transfer (reflection_braid_check i j hij)
  · simpa only [map_mul] using congrArg transfer (reflection_far_check i j hij)
  · simpa only [map_mul] using congrArg transfer (far_mixed_check i j hlo hhi)
  · simpa only [map_mul, map_sub, map_one, source_hi, source_lo] using congrArg transfer (hi_mixed_check i)
  · simpa only [map_mul, map_sub, map_one, source_hi, source_lo] using congrArg transfer (lo_mixed_check i)

theorem freeModel_factors : (ideal 4).ringCon ≤ RingCon.ker freeModel.toRingHom := by
  have h : ideal 4 ≤ TwoSidedIdeal.ker freeModel.toRingHom :=
    TwoSidedIdeal.span_le.mpr (fun r hr =>
      (TwoSidedIdeal.mem_ker freeModel.toRingHom).mpr (freeModel_relator r hr))
  intro a b hab
  have hab' := h ((TwoSidedIdeal.rel_iff (ideal 4) a b).mp hab)
  apply (RingCon.ker_apply _).mpr
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (TwoSidedIdeal.mem_ker _).mp hab'

def representation : H 4 →ₐ[Complex] CompatMatrixObstruction.E :=
  RingCon.liftₐ (ideal 4).ringCon freeModel freeModel_factors

theorem representation_x (j : Fin 4) :
    representation (x 4 j) = - CompatMatrixObstruction.Z j := by
  change freeModel (freeDot j) = _
  rw [freeModel_dot, map_neg]
  rfl

theorem representation_s (i : Fin 3) :
    representation (s 4 i) = CompatMatrixObstruction.S i := by
  change freeModel (freeReflection i) = _
  rw [freeModel_reflection]
  rfl

theorem polynomial_mem (dot : Pol 4 →ₐ[Complex] H 4)
    (hDot : ∀ j, dot (MvPolynomial.X j) = x 4 j) (F : Pol 4) :
    representation (dot F) ∈ Algebra.adjoin Complex (Set.range CompatMatrixObstruction.Z) := by
  let D := Algebra.adjoin Complex (Set.range CompatMatrixObstruction.Z)
  change representation (dot F) ∈ D
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
    exact D.algebraMap_mem c
  | add F G hF hG =>
    rw [map_add, map_add]
    exact D.add_mem hF hG
  | mul_X F j hF =>
    rw [map_mul, map_mul, hDot, representation_x]
    exact D.mul_mem hF (D.neg_mem (Algebra.subset_adjoin (Set.mem_range_self j)))

end
end CompatQuotientModel
