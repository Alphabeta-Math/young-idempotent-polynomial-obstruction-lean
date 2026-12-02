import Proofs.DegenerateAffineHeckeAlgebra
import Proofs.SymmetricGroupCoxeterPresentation
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.MvPolynomial.Basic
set_option maxHeartbeats 2000000

namespace HeckePBW
open DegenerateAffineHeckeAlgebra
open scoped BigOperators

noncomputable section

variable (K : Type*) [Field K] (d : Nat)

abbrev P := MvPolynomial (Fin d) K
abbrev L := FractionRing (P K d)
abbrev W := Equiv.Perm (Fin d)
abbrev B := SkewMonoidAlgebra (L K d) (W d)

def adj (i : Fin (d - 1)) : W d := Equiv.swap (lo i) (hi i)

theorem lo_ne_hi (i : Fin (d - 1)) : lo i ≠ hi i := by
  intro e
  have h := congrArg Fin.val e
  simp [lo, hi] at h

def permute (w : W d) : L K d →+* L K d :=
  IsFractionRing.map (MvPolynomial.renameEquiv K w).injective

@[simp] theorem permute_poly (w : W d) (p : P K d) :
    permute K d w (algebraMap (P K d) (L K d) p) =
      algebraMap (P K d) (L K d) (MvPolynomial.rename w p) := by
  exact IsLocalization.map_eq _ _ p

local instance fractionAction : MulSemiringAction (W d) (L K d) where
  smul w := permute K d w
  one_smul x := by
    change permute K d 1 x = x
    have h : permute K d 1 = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (P K d))
      apply RingHom.ext
      intro p
      change permute K d 1 (algebraMap _ _ p) = algebraMap _ _ p
      rw [permute_poly]
      simp only [Equiv.Perm.coe_one, MvPolynomial.rename_id_apply]
    rw [h]
    rfl
  mul_smul u v x := by
    change permute K d (u * v) x = permute K d u (permute K d v x)
    have h : permute K d (u * v) = (permute K d u).comp (permute K d v) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (P K d))
      apply RingHom.ext
      intro p
      change permute K d (u * v) (algebraMap _ _ p) =
        permute K d u (permute K d v (algebraMap _ _ p))
      simp only [permute_poly, MvPolynomial.rename_rename]
      rfl
    exact DFunLike.congr_fun h x
  smul_zero w := map_zero (permute K d w)
  smul_add w := map_add (permute K d w)
  smul_one w := map_one (permute K d w)
  smul_mul w := map_mul (permute K d w)

theorem smul_def (w : W d) (x : L K d) : w • x = permute K d w x := rfl

@[simp] theorem fixes_scalar (w : W d) (c : K) :
    w • (algebraMap (P K d) (L K d) (MvPolynomial.C c)) =
      algebraMap (P K d) (L K d) (MvPolynomial.C c) := by
  simp [smul_def]

def scalarMap : K →+* B K d :=
  (SkewMonoidAlgebra.singleOneRingHom).comp
    ((algebraMap (P K d) (L K d)).comp MvPolynomial.C)

local instance : Algebra K (B K d) where
  algebraMap := scalarMap K d
  commutes' c f := by
    induction f using SkewMonoidAlgebra.induction_on with
    | zero => simp
    | single w t =>
      change SkewMonoidAlgebra.single (1 : W d) _ * SkewMonoidAlgebra.single w t =
        SkewMonoidAlgebra.single w t * SkewMonoidAlgebra.single (1 : W d) _
      simp only [SkewMonoidAlgebra.single_mul_single, one_mul, mul_one, one_smul, fixes_scalar]
      rw [mul_comm]
    | add f g hf hg => rw [mul_add, add_mul, hf, hg]
  smul c f := scalarMap K d c * f
  smul_def' _ _ := rfl

def includePoly : P K d →ₐ[K] B K d where
  toRingHom := SkewMonoidAlgebra.singleOneRingHom.comp (algebraMap _ _)
  commutes' _ := rfl

def z (i : Fin d) : L K d := algebraMap (P K d) (L K d) (MvPolynomial.X i)

@[simp] theorem smul_z (w : W d) (i : Fin d) : w • z K d i = z K d (w i) := by
  simp [smul_def, z]

def diff (i j : Fin d) : L K d := z K d j - z K d i

@[simp] theorem smul_diff (w : W d) (i j : Fin d) :
    w • diff K d i j = diff K d (w i) (w j) := by simp [diff, smul_sub]

theorem diff_nonzero {i j : Fin d} (h : i ≠ j) : diff K d i j ≠ 0 := by
  classical
  intro e
  have hp : (MvPolynomial.X j - MvPolynomial.X i : P K d) = 0 :=
    (IsFractionRing.injective (P K d) (L K d)) (by simpa [diff, z] using e)
  have hc := congrArg (fun p : P K d => p.coeff (Finsupp.single j 1)) hp
  simpa [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, h, h.symm] using hc

theorem diff_sub_one_nonzero {i j : Fin d} (h : i ≠ j) : diff K d i j - 1 ≠ 0 := by
  classical
  intro e
  have hp : (MvPolynomial.X j - MvPolynomial.X i - 1 : P K d) = 0 :=
    (IsFractionRing.injective (P K d) (L K d)) (by simpa [diff, z] using e)
  have hc := congrArg (fun p : P K d => p.coeff (Finsupp.single j 1)) hp
  have h0 : (Finsupp.single j 1 : Fin d →₀ Nat) ≠ 0 := by simp
  simpa [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, h, h.symm, h0] using hc

end
end HeckePBW
