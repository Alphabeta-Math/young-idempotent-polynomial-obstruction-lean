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
namespace HeckePBW
open DegenerateAffineHeckeAlgebra
open scoped BigOperators

noncomputable section

/- Alphabeta Math, "Degenerate affine Hecke ordered monomials form a basis",
   steps 1.1–4.1 at 363e86f797eea4a7200d9ba311d75b4099d494e4.
   https://github.com/Alphabeta-Math/alphabetamath/blob/363e86f797eea4a7200d9ba311d75b4099d494e4/items/lem-degenerate-affine-hecke-ordered-monomials-form-a-basis.md

   The compiled presentation supplier already constructs the permutation map
   over an arbitrary commutative ring from the native Coxeter connector.
   The connector uses the checked TauCeti type-A equivalence and its simple
   generator formula. The current quotient and its Complex specialization
   agree by reduction, including their generator maps.

   MathOverflow 469530, "Some further observations", infers vanishing of
   e_T (fg) e_S from vanishing of e_T f e_S for symmetric f. Manuscript §4
   gives the leading identity-permutation coefficient (x₁ - 2x₂ + x₃)/18
   of e_column x₁ e_hook. Multiplication by x₁ + x₂ + x₃ preserves its
   nonvanishing. The proof below uses the defining relator ideal and the
   rational crossed product, so this inference is unnecessary.
   https://mathoverflow.net/questions/469530
-/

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

local instance fractionScalarCommutes : SMulCommClass (W d) K (L K d) where
  smul_comm w c f := by
    rw [Algebra.smul_def, Algebra.smul_def]
    change permute K d w (algebraMap K (L K d) c * f) =
      algebraMap K (L K d) c * permute K d w f
    rw [map_mul, IsScalarTower.algebraMap_apply K (P K d) (L K d)]
    exact congrArg (· * permute K d w f) (fixes_scalar K d w c)

def includePoly : P K d →ₐ[K] B K d where
  toRingHom := SkewMonoidAlgebra.singleOneRingHom.comp (algebraMap _ _)
  commutes' c := by
    change SkewMonoidAlgebra.single (1 : W d) (algebraMap (P K d) (L K d) (MvPolynomial.C c)) =
      SkewMonoidAlgebra.single 1 (algebraMap K (L K d) c)
    rw [IsScalarTower.algebraMap_apply K (P K d) (L K d)]
    rfl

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
  simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, h] at hc

theorem diff_sub_one_nonzero {i j : Fin d} (h : i ≠ j) : diff K d i j - 1 ≠ 0 := by
  classical
  intro e
  have hp : (MvPolynomial.X j - MvPolynomial.X i - 1 : P K d) = 0 :=
    (IsFractionRing.injective (P K d) (L K d)) (by simpa [diff, z] using e)
  have hc := congrArg (fun p : P K d => p.coeff (Finsupp.single j 1)) hp
  have h0 : (Finsupp.single j 1 : Fin d →₀ Nat) ≠ 0 := by simp
  simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, h,
    MvPolynomial.coeff_one, Ne.symm h0] at hc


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
    ring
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
      _ = Equiv.swap (lo i) (hi j) :=
        Equiv.swap_mul_swap_mul_swap (lo_ne_hi d j).symm hne.symm
      _ = _ := Equiv.swap_comm _ _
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

section Triangularity

open SkewMonoidAlgebra

def wordPerm (l : List (Fin (d - 1))) : W d := (l.map (adj d)).prod

theorem word_exists (w : W d) : ∃ l, wordPerm d l = w := by
  classical
  cases d with
  | zero =>
    have h : w = 1 := Subsingleton.elim _ _
    exact ⟨[], h.symm⟩
  | succ n =>
    have hr : Set.range (adj (n + 1)) =
        Set.range (fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      congr 1
    have hw : w ∈ Submonoid.closure (Set.range (adj (n + 1))) := by
      rw [hr, Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    exact Submonoid.closure_induction
      (motive := fun v _ => ∃ l, wordPerm (n + 1) l = v)
      (by rintro _ ⟨i, rfl⟩; exact ⟨[i], by simp [wordPerm]⟩)
      ⟨[], rfl⟩
      (by
        rintro _ _ _ _ ⟨l, rfl⟩ ⟨m, rfl⟩
        exact ⟨l ++ m, by simp [wordPerm]⟩)
      hw

theorem length_exists (w : W d) : ∃ n, ∃ l, wordPerm d l = w ∧ l.length = n := by
  obtain ⟨l, hl⟩ := word_exists d w
  exact ⟨l.length, l, hl, rfl⟩

open Classical in
def wordLength (w : W d) : Nat := Nat.find (length_exists d w)

theorem reduced_exists (w : W d) :
    ∃ l, wordPerm d l = w ∧ l.length = wordLength d w := by
  classical
  exact Nat.find_spec (length_exists d w)

theorem length_le (l : List (Fin (d - 1))) : wordLength d (wordPerm d l) ≤ l.length := by
  classical
  exact Nat.find_min' (length_exists d _) ⟨l, rfl, rfl⟩

theorem length_adj_mul (i : Fin (d - 1)) (w : W d) :
    wordLength d (adj d i * w) ≤ wordLength d w + 1 := by
  obtain ⟨l, rfl, hn⟩ := reduced_exists d w
  rw [← hn]
  exact length_le d (i :: l)

def wordModel (l : List (Fin (d - 1))) : B K d :=
  (l.map (reflectionModel K d)).prod

def coefficient (w : W d) : B K d →+ L K d :=
  (Finsupp.applyAddHom w).comp (coeffAddEquiv.toAddMonoidHom :
    B K d →+ (W d →₀ L K d))

theorem wordModel_cons (i : Fin (d - 1)) (l : List (Fin (d - 1))) (w : W d) :
    (wordModel K d (i :: l)).coeff w =
      diag (delta K d i) * (wordModel K d l).coeff w +
        refl (delta K d i) * (adj d i • (wordModel K d l).coeff (adj d i * w)) := by
  change ((single 1 (diag (delta K d i)) + single (adj d i) (refl (delta K d i))) *
    wordModel K d l).coeff w = _
  rw [add_mul, coeff_add, Finsupp.add_apply, coeff_single_one_mul, coeff_single_mul, adj_inv]

-- Each nonzero coefficient comes from an expression taking at most one
-- reflection per letter. At full length every letter must have been taken.
theorem wordModel_bound (l : List (Fin (d - 1))) (w : W d)
    (hw : (wordModel K d l).coeff w ≠ 0) :
    wordLength d w ≤ l.length ∧ (wordLength d w = l.length → w = wordPerm d l) := by
  classical
  induction l generalizing w with
  | nil =>
    have h : w = 1 := by
      by_contra hn
      apply hw
      change (1 : B K d).coeff w = 0
      simp only [one_def, coeff_single_apply, ite_eq_right (Ne.symm hn)]
    subst w
    exact ⟨length_le d [], fun _ => rfl⟩
  | cons i l ih =>
    by_cases h : (wordModel K d l).coeff w = 0
    · have hn : (wordModel K d l).coeff (adj d i * w) ≠ 0 := by
        intro e
        exact hw (by rw [wordModel_cons, h, e, smul_zero, mul_zero, mul_zero, add_zero])
      obtain ⟨hle, heq⟩ := ih (adj d i * w) hn
      have hm := length_adj_mul d i (adj d i * w)
      rw [← mul_assoc, adj_sq, one_mul] at hm
      refine ⟨by simp only [List.length_cons]; omega, fun hfull => ?_⟩
      have hp := heq (by simp only [List.length_cons] at hfull; omega)
      change w = adj d i * wordPerm d l
      rw [← hp, ← mul_assoc, adj_sq, one_mul]
    · have hle := (ih w h).1
      simp only [List.length_cons]
      exact ⟨by omega, fun hfull => by omega⟩

theorem wordModel_top (l : List (Fin (d - 1)))
    (hl : wordLength d (wordPerm d l) = l.length) :
    (wordModel K d l).coeff (wordPerm d l) ≠ 0 := by
  classical
  induction l with
  | nil =>
    change (1 : B K d).coeff 1 ≠ 0
    rw [one_def, coeff_single_apply, ite_eq_left (rfl : (1 : W d) = 1)]
    exact one_ne_zero
  | cons i l ih =>
    change wordLength d (adj d i * wordPerm d l) = l.length + 1 at hl
    have htail : wordLength d (wordPerm d l) = l.length := by
      have h1 := length_le d l
      have h2 := length_adj_mul d i (wordPerm d l)
      omega
    rw [wordModel_cons]
    change diag (delta K d i) * (wordModel K d l).coeff (adj d i * wordPerm d l) +
      refl (delta K d i) * (adj d i • (wordModel K d l).coeff (adj d i * (adj d i * wordPerm d l))) ≠ 0
    have hz : (wordModel K d l).coeff (adj d i * wordPerm d l) = 0 := by
      by_contra hn
      have h := (wordModel_bound K d l _ hn).1
      omega
    rw [hz, mul_zero, zero_add, ← mul_assoc, adj_sq, one_mul]
    apply mul_ne_zero (refl_delta_ne K d i)
    simpa only [smul_def, map_zero] using (permute K d (adj d i)).injective.ne (ih htail)

def imagePerm (w : W d) : B K d := model K d (permutation K d w)

theorem imagePerm_word (l : List (Fin (d - 1))) :
    imagePerm K d (wordPerm d l) = wordModel K d l := by
  induction l with
  | nil => simp [imagePerm, wordPerm, wordModel]
  | cons i l ih =>
    change imagePerm K d (adj d i * wordPerm d l) = reflectionModel K d i * wordModel K d l
    simp only [imagePerm, map_mul, model_adj, ← ih]

theorem imagePerm_top (w : W d) : (imagePerm K d w).coeff w ≠ 0 := by
  obtain ⟨l, rfl, h⟩ := reduced_exists d w
  rw [imagePerm_word]
  exact wordModel_top K d l h.symm

theorem imagePerm_bound (v w : W d) (h : (imagePerm K d v).coeff w ≠ 0) :
    wordLength d w ≤ wordLength d v ∧ (wordLength d w = wordLength d v → w = v) := by
  obtain ⟨l, rfl, hl⟩ := reduced_exists d v
  rw [imagePerm_word] at h
  rw [← hl]
  exact wordModel_bound K d l w h

def modelCombinationTerm (w : W d) : (W d → P K d) →ₗ[K] B K d where
  toFun f := includePoly K d (f w) * imagePerm K d w
  map_add' f g := by
    change includePoly K d (f w + g w) * _ = _
    rw [map_add, add_mul]
  map_smul' c f := by
    change includePoly K d (c • f w) * imagePerm K d w = c •
      (includePoly K d (f w) * imagePerm K d w)
    rw [map_smul]
    exact Algebra.smul_mul_assoc _ _ _

def modelCombination : (W d → P K d) →ₗ[K] B K d :=
  ∑ w : W d, modelCombinationTerm K d w

theorem modelCombination_apply (f : W d → P K d) :
    modelCombination K d f = ∑ w : W d, includePoly K d (f w) * imagePerm K d w := by
  rw [modelCombination, LinearMap.sum_apply]
  rfl

theorem modelCombination_single (w : W d) (p : P K d) :
    modelCombination K d (Pi.single w p) = includePoly K d p * imagePerm K d w := by
  classical
  rw [modelCombination_apply, Finset.sum_eq_single w]
  · rw [Pi.single_eq_same]
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv, map_zero, zero_mul]
  · simp

-- Portal step 3.2. The polynomial-valued coordinates collect all terms of
-- a finite linear relation with the same permutation.
theorem modelCombination_injective : Function.Injective (modelCombination K d) := by
  classical
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  change modelCombination K d f = 0 at hf
  by_contra hf'
  let S := Finset.univ.filter (fun w : W d => f w ≠ 0)
  have hS : S.Nonempty := by
    by_contra h
    apply hf'
    funext w
    by_contra hw
    exact h ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image S (wordLength d) hS
  have hn := (Finset.mem_filter.mp hw).2
  have hc := congrArg (coefficient K d w) hf
  rw [modelCombination_apply, _root_.map_sum, map_zero] at hc
  have he (v : W d) :
      coefficient K d w (includePoly K d (f v) * imagePerm K d v) =
        algebraMap (P K d) (L K d) (f v) * (imagePerm K d v).coeff w := by
    exact coeff_single_one_mul _ _ _
  simp only [he] at hc
  rw [Finset.sum_eq_single w] at hc
  · have hp := (IsFractionRing.injective (P K d) (L K d)).ne hn
    rw [map_zero] at hp
    exact mul_ne_zero hp (imagePerm_top K d w) hc
  · intro v _ hv
    by_cases h : f v = 0
    · simp [h]
    · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hz : (imagePerm K d v).coeff w = 0 := by
        by_contra hne
        obtain ⟨hle, heq⟩ := imagePerm_bound K d v w hne
        exact hv (heq (le_antisymm hle (hmax v hvS))).symm
      rw [hz, mul_zero]
  · simp

end Triangularity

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
  simp only [Function.comp_def, map_pow, polynomial_X]

theorem polynomial_monomial (a : Fin d →₀ Nat) :
    polynomial K d (MvPolynomial.monomial a 1) = ordered K d a := by
  have h := polynomial_ordered K d (Finsupp.equivFunOnFinite a)
  rw [mono_eq, Equiv.symm_apply_apply] at h
  exact h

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
    · change (t.length + 1) + 1 = l.length + 1
      rw [ih (c, t) ht]

theorem cross_word (i : Fin (d - 1)) (l : List (Fin d)) :
    reflection K i * dotWord K d l =
      dotWord K d (l.map (adj d i)) * reflection K i +
        ((corrections K d i l).map (fun (c, t) => c • dotWord K d t)).sum := by
  induction l with
  | nil => simp [corrections, dotWord]
  | cons j l ih =>
    simp only [dotWord, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, cross_one_dot, add_mul, mul_assoc, ih, mul_add, ← Algebra.smul_def]
    simp only [corrections, List.map_cons, List.sum_cons, List.map_map]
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
        simp [mul_add, ih]
    simp only [dotWord] at hs
    rw [hs]
    simp only [Function.comp_def, List.map_cons, List.prod_cons, mul_assoc]
    abel

-- Portal step 3.1 uses the quotient relations directly. The subalgebra of
-- elements preserving the proposed span contains each generator, hence the
-- whole quotient. Applying its elements to 1 proves the spanning claim.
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

theorem model_polynomial :
    (model K d).comp (polynomial K d) = includePoly K d := by
  apply MvPolynomial.algHom_ext
  intro i
  exact (show model K d (polynomial K d (MvPolynomial.X i)) = dotModel K d i by
    rw [polynomial_X, model_dot])

theorem polynomial_injective : Function.Injective (polynomial K d) := by
  intro p q h
  have e (r : P K d) : model K d (polynomial K d r) = includePoly K d r :=
    DFunLike.congr_fun (model_polynomial K d) r
  have he := congrArg (model K d) h
  rw [e, e] at he
  have hc := congrArg (coefficient K d 1) he
  change (SkewMonoidAlgebra.single (1 : W d) (algebraMap (P K d) (L K d) p)).coeff 1 =
    (SkewMonoidAlgebra.single (1 : W d) (algebraMap (P K d) (L K d) q)).coeff 1 at hc
  rw [SkewMonoidAlgebra.coeff_single_apply, SkewMonoidAlgebra.coeff_single_apply,
    ite_eq_left rfl, ite_eq_left rfl] at hc
  exact (IsFractionRing.injective (P K d) (L K d)) hc

theorem independent_family : LinearIndependent K (family K d) := by
  classical
  let b := Pi.basis (fun _ : W d => MvPolynomial.basisMonomials (Fin d) K)
  let f : (Fin d → Nat) × W d → Σ _ : W d, Fin d →₀ Nat :=
    fun p => ⟨p.2, Finsupp.equivFunOnFinite.symm p.1⟩
  have hfi : Function.Injective f := by
    intro p q hpq
    have h1 : p.2 = q.2 := congrArg Sigma.fst hpq
    have h2 : p.1 = q.1 := by
      have h := congrArg (fun t : (Σ _ : W d, Fin d →₀ Nat) =>
        Finsupp.equivFunOnFinite t.2) hpq
      exact (Finsupp.equivFunOnFinite.apply_symm_apply p.1).symm.trans
        (h.trans (Finsupp.equivFunOnFinite.apply_symm_apply q.1))
    exact Prod.ext h2 h1
  have h := (b.linearIndependent.comp f hfi).map' (modelCombination K d)
    ((LinearMap.ker_eq_bot).mpr (modelCombination_injective K d))
  apply LinearIndependent.of_comp (model K d).toLinearMap
  convert h using 1
  funext p
  rcases p with ⟨a, w⟩
  change model K d (ordered K d a * permutation K d w) =
    modelCombination K d (b (f (a, w)))
  rw [map_mul, ← polynomial_ordered]
  have hp := DFunLike.congr_fun (model_polynomial K d) (mono K d a)
  change model K d (polynomial K d (mono K d a)) = includePoly K d (mono K d a) at hp
  rw [hp, mono_eq]
  simp only [b, f, Pi.basis_apply, modelCombination_single, imagePerm]
  rfl

-- Portal step 4.1 applies the basis constructor to steps 3.1 and 3.2.
def basis : Module.Basis ((Fin d → Nat) × W d) K (Quotient K d) :=
  Module.Basis.mk (independent_family K d) (le_of_eq (span_family K d).symm)

theorem basis_apply (p : (Fin d → Nat) × W d) : basis K d p = family K d p :=
  Module.Basis.mk_apply _ _ p

theorem complex_presentation (d : Nat) :
    (DegenerateAffineHeckeAlgebra d).1 = ideal Complex d := rfl

theorem complex_quotientMap (d : Nat) (u : Free Complex d) :
    (show Quotient Complex d from (DegenerateAffineHeckeAlgebra d).2.1 u) =
      quotientMap Complex d u := rfl



section StraighteningBounds

def wordPowers (l : List (Fin d)) : Fin d →₀ Nat :=
  (l.map (fun i => Finsupp.single i 1)).sum

theorem wordPowers_degree (l : List (Fin d)) :
    (∑ i : Fin d, wordPowers d l i) = l.length := by
  induction l with
  | nil => simp [wordPowers]
  | cons j l ih =>
    simp only [wordPowers, List.map_cons, List.sum_cons, Finsupp.add_apply] at ih ⊢
    rw [Finset.sum_add_distrib, ih]
    simp [Finsupp.single_apply, Nat.add_comm]

theorem dotWord_ordered (l : List (Fin d)) :
    dotWord K d l = ordered K d (wordPowers d l) := by
  have h (t : List (Fin d)) :
      (t.map (MvPolynomial.X (R := K))).prod =
        MvPolynomial.monomial (wordPowers d t) 1 := by
    induction t with
    | nil => simp [wordPowers]
    | cons j t ih =>
      simp only [List.map_cons, List.prod_cons, ih, wordPowers, List.sum_cons,
        MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [← polynomial_monomial, ← h]
  simp [dotWord, map_list_prod, List.map_map, Function.comp_def]

-- Dot words of bounded degree with group factor in S.
def wordSpan (S : Subgroup (W d)) (m : Nat) : Submodule K (Quotient K d) :=
  Submodule.span K
    {x | ∃ (l : List (Fin d)) (w : W d),
      l.length ≤ m ∧ w ∈ S ∧ x = dotWord K d l * permutation K d w}

theorem mem_wordSpan (S : Subgroup (W d)) (m : Nat)
    (l : List (Fin d)) (w : W d) (hl : l.length ≤ m) (hw : w ∈ S) :
    dotWord K d l * permutation K d w ∈ wordSpan K d S m :=
  Submodule.subset_span ⟨l, w, hl, hw, rfl⟩

theorem wordSpan_le_orderedSpan (S : Subgroup (W d)) (m : Nat) :
    wordSpan K d S m ≤ Submodule.span K
      {x | ∃ (a : Fin d → Nat) (w : W d),
        (∑ i, a i) ≤ m ∧ w ∈ S ∧ x = family K d (a, w)} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, w, hl, hw, rfl⟩
  apply Submodule.subset_span
  refine ⟨wordPowers d l, w, ?_, hw, ?_⟩
  · simpa only [wordPowers_degree] using hl
  · rw [dotWord_ordered]
    rfl

theorem permutation_adj (i : Fin (d - 1)) :
    permutation K d (adj d i) = reflection K i :=
  permutation_adjacent K d i

theorem cross_error_mem (S : Subgroup (W d)) (m : Nat) (i : Fin (d - 1))
    (l : List (Fin d)) (w : W d) (hl : l.length ≤ m + 1) (hw : w ∈ S) :
    reflection K i * (dotWord K d l * permutation K d w) -
        dotWord K d (l.map (adj d i)) * permutation K d (adj d i * w) ∈
      wordSpan K d S m := by
  rw [← mul_assoc, cross_word, add_mul, mul_assoc, ← permutation_adj K d i,
    ← map_mul, add_sub_cancel_left]
  let t := corrections K d i l
  have ht : ∀ p ∈ t, p.2.length ≤ m := by
    intro p hp
    have he := correction_length K d i l p hp
    omega
  change ((t.map (fun (c, v) => c • dotWord K d v)).sum * permutation K d w) ∈ _
  clear_value t
  induction t with
  | nil => simp
  | cons p t ih =>
    rcases p with ⟨c, v⟩
    simp only [List.map_cons, List.sum_cons, add_mul, smul_mul_assoc]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ c (mem_wordSpan K d S m v w (ht _ (List.mem_cons_self ..)) hw))
      (ih (fun q hq => ht q (List.mem_cons_of_mem _ hq)))

theorem reflection_mul_mem_wordSpan (S : Subgroup (W d)) (m : Nat)
    (i : Fin (d - 1)) (hiS : adj d i ∈ S) {x : Quotient K d}
    (hx : x ∈ wordSpan K d S m) : reflection K i * x ∈ wordSpan K d S m := by
  have hle : wordSpan K d S m ≤
      (wordSpan K d S m).comap (LinearMap.mulLeft K (reflection K i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, w, hl, hw, rfl⟩
    change reflection K i * (dotWord K d l * permutation K d w) ∈ wordSpan K d S m
    have herr := cross_error_mem K d S m i l w (by omega) hw
    have hlead := mem_wordSpan K d S m (l.map (adj d i)) (adj d i * w)
      (by simpa only [List.length_map] using hl) (S.mul_mem hiS hw)
    simpa only [sub_add_cancel] using Submodule.add_mem _ herr hlead
  exact hle hx

theorem wordPerm_mem (S : Subgroup (W d)) (v : List (Fin (d - 1)))
    (hv : ∀ i ∈ v, adj d i ∈ S) : wordPerm d v ∈ S := by
  induction v with
  | nil => exact S.one_mem
  | cons i l ih =>
    exact S.mul_mem (hv i (List.mem_cons_self ..))
      (ih (fun j hj => hv j (List.mem_cons_of_mem _ hj)))

/- The leading dot word has the same length and permuted indices. The
   difference is in the span of shorter words with group factors in the
   given subgroup. Over Complex the quotient is the reviewed presentation
   by complex_presentation. -/
theorem cross_permutation_bound (S : Subgroup (W d)) (m : Nat)
    (v : List (Fin (d - 1))) (hv : ∀ i ∈ v, adj d i ∈ S)
    (l : List (Fin d)) (hl : l.length ≤ m + 1) :
    permutation K d (wordPerm d v) * dotWord K d l -
        dotWord K d (l.map (wordPerm d v)) * permutation K d (wordPerm d v) ∈
      wordSpan K d S m := by
  induction v with
  | nil =>
    simp [wordPerm]
  | cons i v ih =>
    have hiS := hv i (List.mem_cons_self ..)
    have hv' (j) (hj : j ∈ v) := hv j (List.mem_cons_of_mem _ hj)
    have hvS := wordPerm_mem d S v hv'
    have hinter := reflection_mul_mem_wordSpan K d S m i hiS (ih hv')
    have hterm := cross_error_mem K d S m i (l.map (wordPerm d v)) (wordPerm d v)
      (by simpa only [List.length_map] using hl) hvS
    have h := Submodule.add_mem (wordSpan K d S m) hinter hterm
    change permutation K d (adj d i * wordPerm d v) * dotWord K d l -
      dotWord K d (l.map (adj d i * wordPerm d v)) * permutation K d (adj d i * wordPerm d v) ∈ _
    have e : (l.map (wordPerm d v)).map (adj d i) = l.map (adj d i * wordPerm d v) := by
      rw [List.map_map]
      rfl
    rw [map_mul, permutation_adj K d i, mul_assoc]
    simpa only [mul_sub, sub_add_sub_cancel, e, map_mul, permutation_adj K d i] using h

theorem repr_wordSpan_zero
    (b : Module.Basis ((Fin d → Nat) × W d) K (Quotient K d))
    (hb : ∀ p, b p = family K d p) (S : Subgroup (W d)) (m : Nat)
    {x : Quotient K d} (hx : x ∈ wordSpan K d S m)
    (p : (Fin d → Nat) × W d) (hp : m < ∑ i, p.1 i ∨ p.2 ∉ S) :
    b.repr x p = 0 := by
  classical
  let f : Quotient K d →ₗ[K] K := (Finsupp.lapply p).comp b.repr.toLinearMap
  have he : wordSpan K d S m ≤ f.ker := by
    apply (wordSpan_le_orderedSpan K d S m).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨a, w, ha, hw, rfl⟩
    have hn : (a, w) ≠ p := by
      rintro rfl
      exact hp.elim (fun h => (not_lt_of_ge ha) h) (fun h => h hw)
    change b.repr (family K d (a, w)) p = 0
    rw [← hb (a, w), b.repr_self]
    simp [hn]
  exact he hx

theorem cross_leading_coeff
    (b : Module.Basis ((Fin d → Nat) × W d) K (Quotient K d))
    (hb : ∀ p, b p = family K d p) (S : Subgroup (W d))
    (v : List (Fin (d - 1))) (hv : ∀ i ∈ v, adj d i ∈ S)
    (l : List (Fin d)) (p : (Fin d → Nat) × W d) (hp : l.length ≤ ∑ i, p.1 i) :
    b.repr (permutation K d (wordPerm d v) * dotWord K d l) p =
      b.repr (family K d (wordPowers d (l.map (wordPerm d v)), wordPerm d v)) p := by
  change _ = b.repr (ordered K d (wordPowers d (l.map (wordPerm d v))) *
    permutation K d (wordPerm d v)) p
  rw [← dotWord_ordered]
  cases h : l.length with
  | zero =>
    rw [List.length_eq_zero_iff.mp h]
    simp [dotWord]
  | succ m =>
    have hx := cross_permutation_bound K d S m v hv l (by omega)
    have hz := repr_wordSpan_zero K d b hb S m hx p (Or.inl (by omega))
    simpa only [map_sub, Finsupp.sub_apply, sub_eq_zero] using hz

end StraighteningBounds

end
end HeckePBW

theorem DegenerateAffineHeckePBW : (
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
) :=
by
  intro K _ d G A x s lo hi relators I H q
  change ∃ g : Equiv.Perm (Fin d) →* DegenerateAffineHeckeAlgebra.Quotient K d,
    (∀ i : Fin (d - 1), g (HeckePBW.adj d i) =
      DegenerateAffineHeckeAlgebra.reflection K i) ∧
    ∃ b : Module.Basis ((Fin d → Nat) × Equiv.Perm (Fin d)) K
      (DegenerateAffineHeckeAlgebra.Quotient K d),
      ∀ a w, b (a, w) = HeckePBW.ordered K d a * g w
  refine ⟨DegenerateAffineHeckeAlgebra.permutation K d,
    DegenerateAffineHeckeAlgebra.permutation_adjacent K d, ?_⟩
  -- At d = 0 the exponent and permutation types are singletons. The
  -- empty product and the permutation map at 1 give the basis element 1.
  exact ⟨HeckePBW.basis K d, fun a w => HeckePBW.basis_apply K d (a, w)⟩

#print axioms DegenerateAffineHeckePBW
#print axioms HeckePBW.complex_presentation
