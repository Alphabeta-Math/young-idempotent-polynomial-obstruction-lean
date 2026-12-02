import Proofs.DegenerateAffineHeckePBW
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Data.Nat.Factorial.BigOperators

namespace CentreCollapse
open scoped BigOperators
open DegenerateAffineHeckeAlgebra
noncomputable section

abbrev P (n : ℕ) := MvPolynomial (Fin n) Complex
abbrev H (n : ℕ) := Quotient Complex n
abbrev W (n : ℕ) := Equiv.Perm (Fin n)
abbrev Z (n : ℕ) := ↥(MvPolynomial.symmetricSubalgebra (Fin n) Complex)
abbrev Artin (n : ℕ) := (i : Fin n) → Fin (i.val + 1)
abbrev dot (n : ℕ) := polynomial Complex n
abbrev perm (n : ℕ) := permutation Complex n

abbrev polynomialScalars (n : ℕ) : Algebra (Z n) (P n) :=
  RingHom.toAlgebra (Subalgebra.val (MvPolynomial.symmetricSubalgebra _ _)).toRingHom

/- The registered HeckePBW.basis gives polynomial fibers in the permutation
   index. The registered HeckePBW.modelCombination_injective and
   HeckePBW.model_polynomial make the crossed-product model faithful on
   those fibers. The group and polynomial maps come from the compiled
   presentation and agree with the Complex specialization. -/
def fiberIndex (n : ℕ) : ((Fin n → ℕ) × W n) ≃ (Σ _ : W n, Fin n →₀ ℕ) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) Finsupp.equivFunOnFinite.symm).trans
      (Equiv.sigmaEquivProd _ _).symm)

def fibers (n : ℕ) : H n ≃ₗ[Complex] (W n → P n) :=
  (HeckePBW.basis Complex n).equiv (Pi.basis fun _ : W n =>
    MvPolynomial.basisMonomials (Fin n) Complex) (fiberIndex n)

theorem fibers_basis (n : ℕ) (a : Fin n → ℕ) (w : W n) :
    fibers n (HeckePBW.basis Complex n (a, w)) = Pi.single w (HeckePBW.mono Complex n a) := by
  classical
  rw [fibers, Module.Basis.equiv_apply, Pi.basis_apply, HeckePBW.mono_eq]
  rfl

def fiberTerm (n : ℕ) (w : W n) : (W n → P n) →ₗ[Complex] H n where
  toFun f := dot n (f w) * perm n w
  map_add' f g := by change dot n (f w + g w) * _ = _
                     rw [map_add, add_mul]
  map_smul' c f := by
    change dot n (c • f w) * _ = c • (_ * _)
    rw [map_smul, Algebra.smul_mul_assoc]

def fiberSum (n : ℕ) : (W n → P n) →ₗ[Complex] H n :=
  ∑ w, fiberTerm n w

theorem fiberSum_apply (n : ℕ) (f : W n → P n) :
    fiberSum n f = ∑ w, dot n (f w) * perm n w := by
  rw [fiberSum, LinearMap.sum_apply]
  rfl

theorem fiberSum_single (n : ℕ) (w : W n) (f : P n) :
    fiberSum n (Pi.single w f) = dot n f * perm n w := by
  classical
  rw [fiberSum_apply, Finset.sum_eq_single w, Pi.single_eq_same]
  · intro u _ h
    rw [Pi.single_eq_of_ne h, map_zero, zero_mul]
  · simp

theorem fiberSum_eq (n : ℕ) : fiberSum n = (fibers n).symm.toLinearMap := by
  classical
  have h : (fiberSum n).comp (fibers n).toLinearMap = LinearMap.id := by
    apply (HeckePBW.basis Complex n).ext
    rintro ⟨a,w⟩
    change fiberSum n (fibers n (HeckePBW.basis Complex n (a,w))) = _
    rw [fibers_basis, fiberSum_single, HeckePBW.polynomial_ordered, HeckePBW.basis_apply]
    rfl
  apply LinearMap.ext
  intro f
  simpa using congrArg (fun g : H n →ₗ[Complex] H n => g ((fibers n).symm f)) h

local instance (n : ℕ) : MulSemiringAction (W n) (HeckePBW.L Complex n) :=
  HeckePBW.fractionAction Complex n

theorem model_fiberSum (n : ℕ) (f : W n → P n) :
    HeckePBW.model Complex n (fiberSum n f) = HeckePBW.modelCombination Complex n f := by
  rw [fiberSum_apply, _root_.map_sum, HeckePBW.modelCombination_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_mul]
  exact congrArg (· * HeckePBW.imagePerm Complex n w)
    (DFunLike.congr_fun (HeckePBW.model_polynomial Complex n) (f w))

theorem model_injective (n : ℕ) : Function.Injective (HeckePBW.model Complex n) := by
  intro x y h
  have eq (x : H n) : HeckePBW.model Complex n x =
      HeckePBW.modelCombination Complex n (fibers n x) := by
    rw [← model_fiberSum, fiberSum_eq]
    simp
  rw [eq, eq] at h
  exact (fibers n).injective (HeckePBW.modelCombination_injective Complex n h)

theorem symmetricCentral (n : ℕ) (c : Z n) (x : H n) :
    dot n c.val * x = x * dot n c.val := by
  apply model_injective n
  simp only [map_mul]
  rw [show HeckePBW.model Complex n (dot n c.val) = HeckePBW.includePoly Complex n c.val
    from DFunLike.congr_fun (HeckePBW.model_polynomial Complex n) c.val]
  change Commute (SkewMonoidAlgebra.single (1 : W n)
    (algebraMap (P n) (HeckePBW.L Complex n) c.val)) (HeckePBW.model Complex n x)
  generalize HeckePBW.model Complex n x = y
  induction y using SkewMonoidAlgebra.induction_on with
  | zero => exact Commute.zero_right _
  | add f g hf hg => exact hf.add_right hg
  | single w z =>
    show _ * _ = _ * _
    rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single,
      one_smul, one_mul, mul_one, HeckePBW.smul_def, HeckePBW.permute_poly, c.property w,
      mul_comm]

abbrev heckeScalars (n : ℕ) : Algebra (Z n) (H n) :=
  RingHom.toAlgebra' ((dot n).comp (Subalgebra.val
    (MvPolynomial.symmetricSubalgebra (Fin n) Complex))).toRingHom (symmetricCentral n)

theorem centralPBW (n : ℕ) :
    letI := polynomialScalars n
    letI := heckeScalars n
    ∀ artin : Module.Basis (Artin n) (Z n) (P n),
    ∃ b : Module.Basis (Artin n × W n) (Z n) (H n),
      ∀ a w, b (a,w) = dot n (artin a) * perm n w := by
  classical
  letI := polynomialScalars n
  letI := heckeScalars n
  intro artin
  let f : (W n → P n) ≃ₗ[Z n] H n :=
    { (fibers n).symm.toEquiv with
      map_add' := (fibers n).symm.map_add
      map_smul' := by
        intro c v
        change (fibers n).symm (c • v) = c • (fibers n).symm v
        rw [← LinearEquiv.coe_coe, ← fiberSum_eq, fiberSum_apply, fiberSum_apply]
        change (∑ w, dot n (c • v w) * perm n w) =
          dot n c.val * (∑ w, dot n (v w) * perm n w)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        change dot n (c • v w) * perm n w = dot n c.val * (dot n (v w) * perm n w)
        change dot n (c.val * v w) * perm n w = _
        rw [map_mul, mul_assoc] }
  let reindex : (Σ _ : W n, Artin n) ≃ Artin n × W n :=
    (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)
  refine ⟨((Pi.basis fun _ : W n => artin).map f).reindex reindex, ?_⟩
  intro a w
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Pi.basis_apply]
  change (fibers n).symm (Pi.single w (artin a)) = _
  rw [← LinearEquiv.coe_coe, ← fiberSum_eq, fiberSum_single]

theorem cardArtin (n : ℕ) : Fintype.card (Artin n) = n.factorial := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1)]
  exact Finset.prod_range_add_one_eq_factorial n

theorem cardPBW (n : ℕ) : Fintype.card (Artin n × W n) = n.factorial ^ 2 := by
  rw [Fintype.card_prod, cardArtin, Fintype.card_perm, Fintype.card_fin, pow_two]

end
end CentreCollapse
