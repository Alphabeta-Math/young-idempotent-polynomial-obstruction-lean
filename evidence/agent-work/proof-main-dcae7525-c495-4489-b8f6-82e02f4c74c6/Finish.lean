import Corner
import Orthogonal

namespace SymIdealProof

open DegenerateAffineHeckeAlgebra HeckePBW BigOperators
attribute [local instance] HeckePBW.fractionAction HeckePBW.fractionScalarCommutes
noncomputable section

theorem symmetricSum_symmetric : MvPolynomial.IsSymmetric symmetricSum := by
  have hf : MvPolynomial.psum (Fin 3) Complex 1 = symmetricSum := by
    simp [MvPolynomial.psum_one, Fin.sum_univ_three, symmetricSum, add_assoc]
  rw [← hf]
  exact MvPolynomial.psum_isSymmetric _ _ _

theorem lead_coeff_zero_index : lead.coeff (Finsupp.single (0 : Fin 3) 1) = (18 : Complex)⁻¹ := by
  have h10 : Finsupp.single (1 : Fin 3) (1 : Nat) ≠ Finsupp.single 0 1 := by
    intro h
    have h' := congrArg (fun a : Fin 3 →₀ Nat => a 0) h
    simpa [Finsupp.single_apply] using h'
  have h20 : Finsupp.single (2 : Fin 3) (1 : Nat) ≠ Finsupp.single 0 1 := by
    intro h
    have h' := congrArg (fun a : Fin 3 →₀ Nat => a 0) h
    simpa [Finsupp.single_apply] using h'
  rw [lead, two_mul]
  simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, h10, h20]

theorem lead_ne_zero : lead ≠ 0 := by
  intro h
  have hc := lead_coeff_zero_index
  rw [h, MvPolynomial.coeff_zero] at hc
  exact (inv_ne_zero (by norm_num : (18 : Complex) ≠ 0)) hc.symm

theorem symmetricSum_ne_zero : symmetricSum ≠ 0 := by
  have h10 : Finsupp.single (1 : Fin 3) (1 : Nat) ≠ Finsupp.single 0 1 := by
    intro h
    have h' := congrArg (fun a : Fin 3 →₀ Nat => a 0) h
    simpa [Finsupp.single_apply] using h'
  have h20 : Finsupp.single (2 : Fin 3) (1 : Nat) ≠ Finsupp.single 0 1 := by
    intro h
    have h' := congrArg (fun a : Fin 3 →₀ Nat => a 0) h
    simpa [Finsupp.single_apply] using h'
  intro h
  have hc := congrArg (fun p : Poly 3 => p.coeff (Finsupp.single 0 1)) h
  simp [symmetricSum, MvPolynomial.coeff_X, h10, h20] at hc

theorem corner_ne_zero : threeCorner ≠ 0 := by
  intro h
  have hc := corner_identity (a := Finsupp.single (0 : Fin 3) 1) (Finsupp.degree_single _ _)
  rw [h, map_zero, lead_coeff_zero_index] at hc
  exact (inv_ne_zero (by norm_num : (18 : Complex) ≠ 0)) hc.symm

theorem symmetricSum_mul_mem :
    symmetricSum * (MvPolynomial.X 0 : Poly 3) ∈
      Ideal.span {p : Poly 3 | MvPolynomial.IsSymmetric p ∧ MvPolynomial.constantCoeff p = 0} := by
  rw [mul_comm]
  apply Ideal.mul_mem_left
  apply Ideal.subset_span
  exact ⟨symmetricSum_symmetric, by simp [symmetricSum]⟩

-- The faithful PBW representation sends left multiplication by any
-- polynomial to coefficientwise multiplication by its image in the
-- fraction field. This proves the torsion-freeness needed in §4.
theorem dot_mul_ne_zero {n : Nat} {f : Poly n} {y : H n}
    (hf : f ≠ 0) (hy : y ≠ 0) : D n f * y ≠ 0 := by
  intro h
  have he := congrArg (model Complex n) h
  simp only [map_mul, map_zero] at he
  have hm := DFunLike.congr_fun (model_polynomial Complex n) f
  change model Complex n (D n f) = includePoly Complex n f at hm
  rw [hm] at he
  change SkewMonoidAlgebra.single 1 (algebraMap (Poly n) (L Complex n) f) *
    model Complex n y = 0 at he
  apply hy
  apply model_injective n
  rw [map_zero]
  ext w
  have hw := congrArg (fun x : HeckePBW.B Complex n => x.coeff w) he
  simp only [SkewMonoidAlgebra.coeff_single_one_mul, SkewMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hw
  have hi : algebraMap (Poly n) (L Complex n) f ≠ 0 :=
    fun h => hf ((IsFractionRing.injective (Poly n) (L Complex n)) (by simpa using h))
  simpa only [SkewMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    (mul_eq_zero.mp hw).resolve_left hi

end
end SymIdealProof
