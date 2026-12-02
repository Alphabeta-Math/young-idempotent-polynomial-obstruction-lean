import Proofs.DegenerateAffineHeckeAlgebra
import Proofs.SymmetricGroupCoxeterPresentation
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.StdBasis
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
  unfold permute IsFractionRing.map
  exact IsLocalization.map_eq (M := nonZeroDivisors (P K d))
    (T := nonZeroDivisors (P K d)) _ p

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
      simp only [SkewMonoidAlgebra.single_mul_single, one_mul, mul_one, one_smul, RingHom.comp_apply, fixes_scalar]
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
  simpa [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, h, h.symm, MvPolynomial.coeff_one, h0, Ne.symm h0] using hc


/- Portal steps 1.1–2.1. Here z denotes the image of x itself and the
   difference is z_hi - z_lo. Replacing the route's fraction variables by
   their negatives gives these identical formulas. This lets the polynomial
   injection for step 3.2 be the localization map itself. We stay in the
   crossed product so its coefficient calculation needs no faithfulness
   theorem for the operator action and no coinvariant specialization. -/
section Coefficients

variable {F Γ : Type*} [Field F] [Group Γ] [MulSemiringAction Γ F]

open SkewMonoidAlgebra

def diag (u : F) : F := u⁻¹
def refl (u : F) : F := 1 - u⁻¹

def operator (s : Γ) (u : F) : SkewMonoidAlgebra F Γ :=
  single 1 (diag u) + single s (refl u)

@[simp] theorem smul_diag (s : Γ) (u : F) : s • diag u = diag (s • u) :=
  map_inv₀ (MulSemiringAction.toRingHom Γ F s) u

@[simp] theorem smul_refl (s : Γ) (u : F) : s • refl u = refl (s • u) := by
  change (MulSemiringAction.toRingHom Γ F s) (1 - u⁻¹) = 1 - (s • u)⁻¹
  rw [map_sub, map_one, map_inv₀]
  rfl

theorem operator_square (s : Γ) (u : F) (hs : s * s = 1) (hu : u ≠ 0)
    (h : s • u = -u) : operator s u ^ 2 = 1 := by
  have h1 : diag u * diag u + refl u * refl (-u) = 1 := by
    simp only [diag, refl, inv_neg]
    field_simp
    <;> ring
  have h2 : diag u * refl u + refl u * diag (-u) = 0 := by
    simp only [diag, refl, inv_neg]
    ring
  rw [pow_two, operator, add_mul, mul_add, mul_add]
  simp only [single_mul_single, one_mul, mul_one, one_smul, smul_diag, smul_refl, hs, h]
  rw [show _ + _ = (single (1 : Γ) (diag u * diag u) + single 1 (refl u * refl (-u))) +
      (single s (diag u * refl u) + single s (refl u * diag (-u))) by abel]
  rw [← single_add, ← single_add, h1, h2, single_zero, add_zero, one_def]

theorem operator_far (s t : Γ) (u v : F) (hst : s * t = t * s)
    (hu : t • u = u) (hv : s • v = v) : operator s u * operator t v = operator t v * operator s u := by
  simp only [operator, mul_add, add_mul, single_mul_single, one_mul, mul_one, one_smul,
    smul_diag, smul_refl, hu, hv, hst, mul_comm (diag u), mul_comm (refl u)]
  abel

-- The triple expands into eight terms. Two terms contribute to each
-- of the identity and s coefficients.
theorem triple (s t : Γ) (u v c : F) (hs : s * s = 1)
    (hsu : s • u = -u) (hsv : s • v = c) (hsc : s • c = v) (htu : t • u = c) :
    operator s u * operator t v * operator s u =
      single 1 (diag u * diag v * diag u + refl u * diag c * refl (-u)) +
      single s (diag u * diag v * refl u + refl u * diag c * diag (-u)) +
      single t (diag u * refl v * diag c) +
      single (t * s) (diag u * refl v * refl c) +
      single (s * t) (refl u * refl c * diag v) +
      single (s * t * s) (refl u * refl c * refl v) := by
  simp only [operator, mul_add, add_mul, single_mul_single, one_mul, mul_one, one_smul,
    smul_diag, smul_refl, mul_smul, hs, hsu, hsv, hsc, htu, single_add]
  abel

theorem operator_braid (s t : Γ) (u v c : F) (hs : s * s = 1) (ht : t * t = 1)
    (hbraid : s * t * s = t * s * t)
    (hu : u ≠ 0) (hv : v ≠ 0) (hc : c ≠ 0) (hc' : c = u + v)
    (hsu : s • u = -u) (htv : t • v = -v)
    (hsv : s • v = c) (htu : t • u = c) (hsc : s • c = v) (htc : t • c = u) :
    operator s u * operator t v * operator s u = operator t v * operator s u * operator t v := by
  rw [triple s t u v c hs hsu hsv hsc htu, triple t s v u c ht htv htu htc hsv]
  have idCoe (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : c = x + y) :
      diag x * diag y * diag x + refl x * diag c * refl (-x) = (x * y + 1) / (x * y * c) := by
    simp only [diag, refl, inv_neg]
    field_simp
    rw [hxy]
    ring
  have reflCoe (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : c = x + y) :
      diag x * diag y * refl x + refl x * diag c * diag (-x) =
        diag y * refl x * diag c := by
    simp only [diag, refl, inv_neg]
    field_simp
    rw [hxy]
    ring
  rw [idCoe u v hu hv hc', idCoe v u hv hu (by rw [hc', add_comm]),
    reflCoe u v hu hv hc', reflCoe v u hv hu (by rw [hc', add_comm]), hbraid]
  simp only [mul_comm v u, mul_left_comm, mul_comm, mul_assoc]
  abel

-- The identity term records the mixed-commutator scalar.
theorem operator_cross (s : Γ) (u x y : F) (h : s • x = y) :
    operator s u * single 1 x - single 1 y * operator s u =
      single 1 (diag u * (x - y)) := by
  simp only [operator, add_mul, mul_add, single_mul_single, mul_one, one_mul, one_smul, h]
  rw [mul_comm y, mul_comm y, mul_sub]
  change _ = (singleAddHom (1 : Γ)) (diag u * x - diag u * y)
  rw [map_sub]
  change _ = single 1 (diag u * x) - single 1 (diag u * y)
  abel

end Coefficients

section Representation

open SkewMonoidAlgebra

def delta (i : Fin (d - 1)) : L K d := diff K d (lo i) (hi i)

def dotModel (j : Fin d) : B K d := single 1 (z K d j)
def reflectionModel (i : Fin (d - 1)) : B K d := operator (adj d i) (delta K d i)

theorem adj_sq (i : Fin (d - 1)) : adj d i * adj d i = 1 := by
  apply Equiv.ext
  intro j
  exact Equiv.swap_apply_self (lo i) (hi i) j

theorem adj_inv (i : Fin (d - 1)) : (adj d i)⁻¹ = adj d i :=
  inv_eq_of_mul_eq_one_right (adj_sq d i)

theorem delta_ne (i : Fin (d - 1)) : delta K d i ≠ 0 :=
  diff_nonzero K d (lo_ne_hi d i)

theorem refl_delta_ne (i : Fin (d - 1)) : refl (delta K d i) ≠ 0 := by
  intro h
  have e : 1 - (delta K d i)⁻¹ = 0 := h
  have q := congrArg (· * delta K d i) e
  simp only [sub_mul, one_mul, inv_mul_cancel₀ (delta_ne K d i), zero_mul] at q
  exact diff_sub_one_nonzero K d (lo_ne_hi d i) q

theorem adj_delta_self (i : Fin (d - 1)) : adj d i • delta K d i = -delta K d i := by
  simp [delta, diff, adj, smul_sub, neg_sub]

theorem reflModel_sq (i : Fin (d - 1)) : reflectionModel K d i ^ 2 = 1 :=
  operator_square _ _ (adj_sq d i) (delta_ne K d i) (adj_delta_self K d i)

theorem endpoints_far (i j : Fin (d - 1))
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    lo i ≠ lo j ∧ lo i ≠ hi j ∧ hi i ≠ lo j ∧ hi i ≠ hi j := by
  simp only [ne_eq, Fin.ext_iff, lo, hi]
  omega

theorem reflModel_far (i j : Fin (d - 1))
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    reflectionModel K d i * reflectionModel K d j = reflectionModel K d j * reflectionModel K d i := by
  obtain ⟨hll, hlh, hhl, hhh⟩ := endpoints_far d i j h
  have h₁ : adj d i (lo j) = lo j :=
    Equiv.swap_apply_of_ne_of_ne hll.symm hhl.symm
  have h₂ : adj d i (hi j) = hi j :=
    Equiv.swap_apply_of_ne_of_ne hlh.symm hhh.symm
  have h₃ : adj d j (lo i) = lo i := Equiv.swap_apply_of_ne_of_ne hll hlh
  have h₄ : adj d j (hi i) = hi i := Equiv.swap_apply_of_ne_of_ne hhl hhh
  apply operator_far
  · change Equiv.swap (lo i) (hi i) * adj d j = adj d j * Equiv.swap (lo i) (hi i)
    rw [Equiv.swap_mul_eq_mul_swap, adj_inv, h₃, h₄]
  · simp only [delta, smul_diff, h₃, h₄]
  · simp only [delta, smul_diff, h₁, h₂]

theorem diff_chain (x y z' : Fin d) :
    diff K d x z' = diff K d x y + diff K d y z' := by
  simp only [diff]
  abel

theorem reflModel_braid (i j : Fin (d - 1)) (h : j.val = i.val + 1) :
    reflectionModel K d i * reflectionModel K d j * reflectionModel K d i =
      reflectionModel K d j * reflectionModel K d i * reflectionModel K d j := by
  have he : hi i = lo j := Fin.ext h.symm
  have hne : lo i ≠ hi j := by
    simp only [ne_eq, Fin.ext_iff, lo, hi]
    omega
  let c := diff K d (lo i) (hi j)
  have e₁ : adj d i (lo i) = lo j := by simp [adj, he]
  have e₂ : adj d j (hi j) = hi i := by simp [adj, he]
  have e₃ : adj d i (hi j) = hi j :=
    Equiv.swap_apply_of_ne_of_ne hne.symm (he ▸ (lo_ne_hi d j).symm)
  have e₄ : adj d j (lo i) = lo i :=
    Equiv.swap_apply_of_ne_of_ne (he ▸ lo_ne_hi d i) hne
  have e₅ : adj d i (lo j) = lo i := by rw [← he]; simp [adj]
  have e₆ : adj d j (hi i) = hi j := by rw [he]; simp [adj]
  apply operator_braid (c := c) _ _ _ _ (adj_sq d i) (adj_sq d j)
  · have hxy : lo i ≠ lo j := by rw [← he]; exact lo_ne_hi d i
    change Equiv.swap (lo i) (hi i) * Equiv.swap (lo j) (hi j) * Equiv.swap (lo i) (hi i) =
      Equiv.swap (lo j) (hi j) * Equiv.swap (lo i) (hi i) * Equiv.swap (lo j) (hi j)
    rw [he, Equiv.swap_mul_swap_mul_swap hxy hne]
    calc
      _ = Equiv.swap (lo j) (lo i) * Equiv.swap (hi j) (lo j) * Equiv.swap (lo j) (lo i) := by
        rw [Equiv.swap_comm (lo j) (lo i), Equiv.swap_comm (hi j) (lo j)]
      _ = _ := Equiv.swap_mul_swap_mul_swap (lo_ne_hi d j).symm hne.symm
  · exact delta_ne K d i
  · exact delta_ne K d j
  · exact diff_nonzero K d hne
  · unfold c delta
    rw [diff_chain K d (lo i) (hi i) (hi j), he]
  · exact adj_delta_self K d i
  · exact adj_delta_self K d j
  · simp only [delta, smul_diff, e₅, e₃, c]
  · simp only [delta, smul_diff, e₄, e₆, c]
  · simp only [c, smul_diff, e₁, e₃, delta]
  · simp only [c, smul_diff, e₄, e₂, delta]

theorem reflModel_cross (i : Fin (d - 1)) (j : Fin d) :
    reflectionModel K d i * dotModel K d j -
      dotModel K d (adj d i j) * reflectionModel K d i =
    single 1 (diag (delta K d i) * (z K d j - z K d (adj d i j))) :=
  operator_cross _ _ _ _ (smul_z K d _ _)

theorem reflModel_hi (i : Fin (d - 1)) :
    reflectionModel K d i * dotModel K d (hi i) -
      dotModel K d (lo i) * reflectionModel K d i = 1 := by
  have h := reflModel_cross K d i (hi i)
  simp only [adj, Equiv.swap_apply_right] at h
  change _ = single 1 ((delta K d i)⁻¹ * delta K d i) at h
  simpa only [inv_mul_cancel₀ (delta_ne K d i), one_def] using h

theorem reflModel_lo (i : Fin (d - 1)) :
    dotModel K d (hi i) * reflectionModel K d i -
      reflectionModel K d i * dotModel K d (lo i) = 1 := by
  have h := reflModel_cross K d i (lo i)
  have hn : z K d (lo i) - z K d (hi i) = -delta K d i := by
    simp [delta, diff]
  simp only [adj, Equiv.swap_apply_left, hn, diag, mul_neg,
    inv_mul_cancel₀ (delta_ne K d i), single_neg, ← one_def] at h
  simpa only [neg_sub, neg_neg] using congrArg Neg.neg h

theorem reflModel_other (i : Fin (d - 1)) (j : Fin d) (hj : j ≠ lo i) (hj' : j ≠ hi i) :
    reflectionModel K d i * dotModel K d j = dotModel K d j * reflectionModel K d i := by
  simpa only [adj, Equiv.swap_apply_of_ne_of_ne hj hj', sub_self, mul_zero, single_zero,
    sub_eq_zero] using reflModel_cross K d i j

def freeModel : Free K d →ₐ[K] B K d :=
  FreeAlgebra.lift K (Sum.elim (dotModel K d) (reflectionModel K d))

@[simp] theorem freeModel_dot (i : Fin d) : freeModel K d (freeDot K i) = dotModel K d i :=
  FreeAlgebra.lift_ι_apply _ _

@[simp] theorem freeModel_reflection (i : Fin (d - 1)) :
    freeModel K d (freeReflection K i) = reflectionModel K d i :=
  FreeAlgebra.lift_ι_apply _ _

theorem model_kernel : (ideal K d).ringCon ≤ RingCon.ker (freeModel K d).toRingHom := by
  have hk : ideal K d ≤ TwoSidedIdeal.ker (freeModel K d) := by
    apply TwoSidedIdeal.span_le.mpr
    intro r hr
    apply (TwoSidedIdeal.mem_ker (freeModel K d)).2
    rcases hr with ⟨i, j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩ |
      ⟨i, j, h₁, h₂, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [map_sub, map_mul, freeModel_dot, dotModel, single_mul_single, mul_one,
        one_smul, mul_comm (z K d i), sub_self]
    · simp only [map_sub, map_pow, map_one, freeModel_reflection, reflModel_sq, sub_self]
    · simp only [map_sub, map_mul, freeModel_reflection, reflModel_braid K d i j h, sub_self]
    · simp only [map_sub, map_mul, freeModel_reflection, reflModel_far K d i j h, sub_self]
    · simp only [map_sub, map_mul, freeModel_reflection, freeModel_dot,
        reflModel_other K d i j h₁ h₂, sub_self]
    · simp only [map_sub, map_mul, map_one, freeModel_reflection, freeModel_dot, reflModel_hi, sub_self]
    · simp only [map_sub, map_mul, map_one, freeModel_reflection, freeModel_dot, reflModel_lo, sub_self]
  intro a b hab
  exact (TwoSidedIdeal.ker_ringCon (freeModel K d)).mp
    (TwoSidedIdeal.ringCon_le_iff.mp hk hab)

def model : Quotient K d →ₐ[K] B K d :=
  RingCon.liftₐ _ (freeModel K d) (model_kernel K d)

@[simp] theorem model_dot (i : Fin d) : model K d (dot K i) = dotModel K d i := by
  change RingCon.liftₐ _ _ _ (↑(freeDot K i) : Quotient K d) = _
  rw [RingCon.liftₐ_mk, freeModel_dot]

@[simp] theorem model_adj (i : Fin (d - 1)) :
    model K d (permutation K d (adj d i)) = reflectionModel K d i := by
  rw [adj, permutation_adjacent]
  change RingCon.liftₐ _ _ _ (↑(freeReflection K i) : Quotient K d) = _
  rw [RingCon.liftₐ_mk, freeModel_reflection]

end Representation

end
end HeckePBW
namespace HeckePBW
open DegenerateAffineHeckeAlgebra
open scoped BigOperators

noncomputable section
variable (K : Type*) [Field K] (d : Nat)

def ordered (a : Fin d → Nat) : Quotient K d :=
  (List.ofFn fun i => dot K i ^ a i).prod

def family (p : (Fin d → Nat) × W d) : Quotient K d :=
  ordered K d p.1 * permutation K d p.2

def mono (a : Fin d → Nat) : P K d :=
  (List.ofFn fun i => (MvPolynomial.X i : P K d) ^ a i).prod

theorem mono_eq (a : Fin d → Nat) :
    mono K d a = (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a)) 1 := by
  rw [mono, List.prod_ofFn, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype]
  · rfl
  · intro i
    exact pow_zero _

theorem polynomial_ordered (a : Fin d → Nat) : polynomial K d (mono K d a) = ordered K d a := by
  rw [mono, ordered, map_list_prod, List.map_ofFn]
  rfl

theorem polynomial_monomial (a : Fin d →₀ Nat) :
    polynomial K d (MvPolynomial.monomial a 1) = ordered K d a := by
  simpa only [mono_eq, Equiv.symm_apply_apply] using
    polynomial_ordered K d (Finsupp.equivFunOnFinite a)

theorem dotWord_mem (N : Submodule K (Quotient K d))
    (h : ∀ p, family K d p ∈ N) (l : List (Fin d)) (w : W d) :
    (l.map (dot K)).prod * permutation K d w ∈ N := by
  let p := (l.map (MvPolynomial.X (R := K))).prod
  have hp : polynomial K d p = (l.map (dot K)).prod := by
    rw [map_list_prod, List.map_map]
    simp [Function.comp_def]
  rw [← hp]
  let f : P K d →ₗ[K] Quotient K d :=
    (LinearMap.mulRight K (permutation K d w)).comp (polynomial K d).toLinearMap
  change f p ∈ N
  have he : Submodule.span K (Set.range (MvPolynomial.basisMonomials (Fin d) K)) ≤ N.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change polynomial K d (MvPolynomial.monomial a 1) * permutation K d w ∈ N
    rw [polynomial_monomial]
    exact h (a, w)
  rw [Module.Basis.span_eq] at he
  exact he (Submodule.mem_top : p ∈ ⊤)

def dotWord (l : List (Fin d)) : Quotient K d := (l.map (dot K)).prod

def crossScalar (i : Fin (d - 1)) (j : Fin d) : K :=
  if j = hi i then 1 else if j = lo i then -1 else 0

theorem cross_one_dot (i : Fin (d - 1)) (j : Fin d) :
    reflection K i * dot K j =
      dot K (adj d i j) * reflection K i + algebraMap K _ (crossScalar K d i j) := by
  by_cases h : j = hi i
  · subst j
    simp only [crossScalar, ite_eq_left, map_one, adj, Equiv.swap_apply_right]
    exact sub_eq_iff_eq_add'.mp (reflection_dot_hi K i)
  by_cases h' : j = lo i
  · subst j
    simp only [crossScalar, ite_eq_right h, ite_eq_left, map_neg, map_one, adj, Equiv.swap_apply_left]
    have e := eq_add_of_sub_eq (dot_hi_reflection K i)
    rw [e]
    abel
  · simp only [crossScalar, ite_eq_right h, ite_eq_right h', map_zero, add_zero, adj,
      Equiv.swap_apply_of_ne_of_ne h' h]
    exact (reflection_dot_commute K i j h' h).eq

-- The correction list deletes one dot at each term and leaves the group
-- factor unchanged. The leading word permutes every dot once.
def corrections (i : Fin (d - 1)) : List (Fin d) → List (K × List (Fin d))
  | [] => []
  | j :: l => (crossScalar K d i j, l) ::
      (corrections i l).map (fun (c, t) => (c, adj d i j :: t))

theorem correction_length (i : Fin (d - 1)) (l : List (Fin d))
    (p : K × List (Fin d)) (hp : p ∈ corrections K d i l) :
    p.2.length + 1 = l.length := by
  induction l generalizing p with
  | nil => simp [corrections] at hp
  | cons j l ih =>
    simp only [corrections, List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨⟨c, t⟩, ht, rfl⟩
    · rfl
    · exact ih (c, t) ht

theorem cross_word (i : Fin (d - 1)) (l : List (Fin d)) :
    reflection K i * dotWord K d l =
      dotWord K d (l.map (adj d i)) * reflection K i +
        ((corrections K d i l).map (fun (c, t) => c • dotWord K d t)).sum := by
  induction l with
  | nil => simp [corrections, dotWord]
  | cons j l ih =>
    simp only [dotWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, cross_one_dot, add_mul, mul_assoc, ih, mul_add, ← Algebra.smul_def]
    simp only [corrections, List.map_cons, List.sum_cons, List.map_map, Function.comp_apply]
    simp only [← dotWord, List.map_cons, List.prod_cons] at *
    have hs :
        dot K (adj d i j) *
            ((corrections K d i l).map (fun (c, t) => c • dotWord K d t)).sum =
          ((corrections K d i l).map (fun (c, t) =>
            c • (dot K (adj d i j) * dotWord K d t))).sum := by
      generalize corrections K d i l = t
      induction t with
      | nil => simp
      | cons p t ih =>
        rcases p with ⟨c, u⟩
        simp [mul_add, mul_smul_comm, ih]
    simp only [dotWord, List.map_cons, List.prod_cons] at hs
    rw [hs]
    simp only [dotWord, List.map_cons, List.prod_cons]
    simp only [mul_assoc]
    abel

theorem span_family : Submodule.span K (Set.range (family K d)) = ⊤ := by
  let N := Submodule.span K (Set.range (family K d))
  have hmem (l : List (Fin d)) (w : W d) : dotWord K d l * permutation K d w ∈ N :=
    dotWord_mem K d N (fun p => Submodule.subset_span (Set.mem_range_self p)) l w
  have hspan : N ≤ Submodule.span K
      (Set.range fun p : List (Fin d) × W d => dotWord K d p.1 * permutation K d p.2) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, w⟩, rfl⟩
    apply Submodule.subset_span
    let l := (List.ofFn fun i : Fin d => List.replicate (a i) i).flatten
    refine ⟨(l, w), congrArg (· * permutation K d w) ?_⟩
    simp [l, dotWord, ordered, List.map_flatten, List.prod_flatten,
      List.map_ofFn, List.prod_replicate, Function.comp_def]
  let T := Submodule.span K
      (Set.range fun p : List (Fin d) × W d => dotWord K d p.1 * permutation K d p.2)
  have hdot (i : Fin d) (u : Quotient K d) (hu : u ∈ N) : dot K i * u ∈ N := by
    have h : T ≤ N.comap (LinearMap.mulLeft K (dot K i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨l,w⟩, rfl⟩
      change dot K i * (dotWord K d l * permutation K d w) ∈ N
      rw [← mul_assoc]
      exact hmem (i :: l) w
    exact h (hspan hu)
  have hreflection (i : Fin (d - 1)) (u : Quotient K d) (hu : u ∈ N) :
      reflection K i * u ∈ N := by
    have h : T ≤ N.comap (LinearMap.mulLeft K (reflection K i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨l,w⟩, rfl⟩
      change reflection K i * (dotWord K d l * permutation K d w) ∈ N
      rw [← mul_assoc, cross_word, add_mul, mul_assoc, ← permutation_adjacent,
        ← map_mul]
      apply N.add_mem (hmem _ _)
      generalize corrections K d i l = t
      induction t with
      | nil => simp
      | cons p t ih =>
        rcases p with ⟨c, v⟩
        simp only [List.map_cons, List.sum_cons, add_mul, smul_mul_assoc]
        exact N.add_mem (N.smul_mem c (hmem _ _)) ih
    exact h (hspan hu)
  let U : Subalgebra K (Quotient K d) :=
    { carrier := {u | ∀ v ∈ N, u * v ∈ N}
      mul_mem' := fun hu hv t ht => by rw [mul_assoc]; exact hu _ (hv _ ht)
      one_mem' := by simp
      add_mem' := fun hu hv t ht => by rw [add_mul]; exact N.add_mem (hu _ ht) (hv _ ht)
      zero_mem' := by simp
      algebraMap_mem' := fun c v hv => by rw [← Algebra.smul_def]; exact N.smul_mem c hv }
  have hgen : Algebra.adjoin K (Set.range (fun g : Generators d =>
      quotientMap K d (FreeAlgebra.ι K g))) ≤ U := by
    apply Algebra.adjoin_le
    rintro _ ⟨i | i, rfl⟩
    · exact hdot i
    · exact hreflection i
  rw [adjoin_quotient_generators] at hgen
  refine top_unique fun u _ => ?_
  have hu : u ∈ U := hgen trivial
  have hone : (1 : Quotient K d) ∈ N := by
    simpa [dotWord] using hmem [] 1
  simpa only [mul_one] using (show u * 1 ∈ N from hu 1 hone)

end
end HeckePBW
