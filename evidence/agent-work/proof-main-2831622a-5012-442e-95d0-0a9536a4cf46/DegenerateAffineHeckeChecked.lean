import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.Algebra.MvPolynomial.Eval
import Proofs.SymmetricGroupCoxeterPresentation

set_option maxHeartbeats 2000000

namespace DegenerateAffineHeckeAlgebra

/- The engine places support before the reviewed definition. These abbreviations
   match its seven relator families and quotient map definitionally at K = Complex.
   The scalar ring is kept symbolic because the same presentation occurs in the
   reviewed PBW endpoint over a field. The empty Fin index types implement
   the boundary cases in portal step 1.1. -/
abbrev Generators (d : Nat) := Sum (Fin d) (Fin (d - 1))

def lo {d : Nat} (i : Fin (d - 1)) : Fin d :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩

def hi {d : Nat} (i : Fin (d - 1)) : Fin d :=
  ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩

variable (K : Type*) [CommRing K]

abbrev Free (d : Nat) := FreeAlgebra K (Generators d)

def freeDot {d : Nat} (i : Fin d) : Free K d :=
  FreeAlgebra.ι K (Sum.inl i : Generators d)

def freeReflection {d : Nat} (i : Fin (d - 1)) : Free K d :=
  FreeAlgebra.ι K (Sum.inr i : Generators d)

def relators (d : Nat) : Set (Free K d) :=
  let x := freeDot K (d := d)
  let s := freeReflection K (d := d)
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

abbrev ideal (d : Nat) : TwoSidedIdeal (Free K d) := TwoSidedIdeal.span (relators K d)

abbrev Quotient (d : Nat) := RingCon.Quotient (TwoSidedIdeal.ringCon (ideal K d))

def quotientMap (d : Nat) : Free K d →ₐ[K] Quotient K d :=
  RingCon.mkₐ K (TwoSidedIdeal.ringCon (ideal K d))

def dot {d : Nat} (i : Fin d) : Quotient K d := quotientMap K d (freeDot K i)

def reflection {d : Nat} (i : Fin (d - 1)) : Quotient K d :=
  quotientMap K d (freeReflection K (d := d) i)

/- In the portal definition (lines 50–63), each relation polynomial lies in
   the generated ideal. The reviewed carrier uses the congruence of this ideal.
   Its quotient-map kernel yields the rewrite rules used in portal step 1.4. -/
theorem quotientMap_relator {d : Nat} {r : Free K d} (hr : r ∈ relators K d) :
    quotientMap K d r = 0 := by
  let q := (ideal K d).ringCon.mk'
  change q r = 0
  apply (TwoSidedIdeal.mem_ker q).mp
  change r ∈ TwoSidedIdeal.ker (ideal K d).ringCon.mk'
  rw [TwoSidedIdeal.ker_ringCon_mk']
  exact TwoSidedIdeal.subset_span hr

theorem dot_commute {d : Nat} (i j : Fin d) : Commute (dot K i) (dot K j) := by
  have h := quotientMap_relator K (d := d) (r := freeDot K i * freeDot K j -
    freeDot K j * freeDot K i) (Or.inl ⟨i, j, rfl⟩)
  simpa only [map_sub, map_mul, sub_eq_zero, dot, Commute, SemiconjBy] using h

theorem reflection_sq {d : Nat} (i : Fin (d - 1)) : reflection K (d := d) i ^ 2 = 1 := by
  have h := quotientMap_relator K (d := d) (r := freeReflection K (d := d) i ^ 2 - 1)
    (Or.inr (Or.inl ⟨i, rfl⟩))
  simpa only [map_sub, map_pow, map_one, sub_eq_zero, reflection] using h

theorem reflection_braid {d : Nat} (i j : Fin (d - 1)) (hij : j.val = i.val + 1) :
    reflection K (d := d) i * reflection K j * reflection K i =
      reflection K j * reflection K i * reflection K j := by
  let s := freeReflection K (d := d)
  have h := quotientMap_relator K (d := d) (r := s i * s j * s i - s j * s i * s j)
    (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩)))
  simpa only [map_sub, map_mul, sub_eq_zero, reflection, s] using h

theorem reflection_far_commute {d : Nat} (i j : Fin (d - 1))
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    Commute (reflection K (d := d) i) (reflection K j) := by
  let s := freeReflection K (d := d)
  have h := quotientMap_relator K (d := d) (r := s i * s j - s j * s i)
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl⟩))))
  simpa only [map_sub, map_mul, sub_eq_zero, reflection, s, Commute, SemiconjBy] using h

theorem reflection_dot_commute {d : Nat} (i : Fin (d - 1)) (j : Fin d)
    (hlo : j ≠ lo i) (hhi : j ≠ hi i) :
    Commute (reflection K i) (dot K j) := by
  let s := freeReflection K (d := d)
  let x := freeDot K (d := d)
  have h := quotientMap_relator K (d := d) (r := s i * x j - x j * s i)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, hlo, hhi, rfl⟩)))))
  simpa only [map_sub, map_mul, sub_eq_zero, reflection, dot, s, x, Commute, SemiconjBy] using h

theorem reflection_dot_hi {d : Nat} (i : Fin (d - 1)) :
    reflection K (d := d) i * dot K (hi i) - dot K (lo i) * reflection K i = 1 := by
  let s := freeReflection K (d := d)
  let x := freeDot K (d := d)
  have h := quotientMap_relator K (d := d) (r := s i * x (hi i) - x (lo i) * s i - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))))
  simpa only [map_sub, map_mul, map_one, sub_eq_zero, reflection, dot, s, x] using h

theorem dot_hi_reflection {d : Nat} (i : Fin (d - 1)) :
    dot K (hi i) * reflection K (d := d) i - reflection K i * dot K (lo i) = 1 := by
  let s := freeReflection K (d := d)
  let x := freeDot K (d := d)
  have h := quotientMap_relator K (d := d) (r := x (hi i) * s i - s i * x (lo i) - 1)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩))))))
  simpa only [map_sub, map_mul, map_one, sub_eq_zero, reflection, dot, s, x] using h

theorem adjoin_quotient_generators (d : Nat) :
    Algebra.adjoin K (Set.range (fun g : Generators d => quotientMap K d (FreeAlgebra.ι K g))) =
      ⊤ := by
  change Algebra.adjoin K (Set.range (quotientMap K d ∘ FreeAlgebra.ι K)) = ⊤
  rw [Set.range_comp, Algebra.adjoin_image, FreeAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).2 (RingCon.mkₐ_surjective _)

private theorem dotRange_pairwise (d : Nat) : (Set.range (dot K (d := d))).Pairwise Commute := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact dot_commute K i j

/- The ambient quotient can be noncommutative. The polynomial map evaluates
   into the commutative subalgebra generated by the dots, then includes it. -/
open scoped IsMulCommutative in
noncomputable def polynomial (d : Nat) : MvPolynomial (Fin d) K →ₐ[K] Quotient K d := by
  let S := Algebra.adjoin K (Set.range (dot K (d := d)))
  letI : IsMulCommutative S := Algebra.isMulCommutative_adjoin K (dotRange_pairwise K d)
  let x : Fin d → S := fun i => ⟨dot K i, Algebra.subset_adjoin (Set.mem_range_self i)⟩
  exact S.val.comp (MvPolynomial.aeval x)

@[simp] theorem polynomial_X (d : Nat) (i : Fin d) :
    polynomial K d (MvPolynomial.X i) = dot K i := by
  simp [polynomial]

private def coxeterRelators (d : Nat) : Set (FreeGroup (Fin (d - 1))) :=
  let s : Fin (d - 1) → FreeGroup (Fin (d - 1)) := FreeGroup.of
  {r |
    (∃ i : Fin (d - 1), r = s i ^ 2) ∨
    (∃ i j : Fin (d - 1), j.val = i.val + 1 ∧
      r = (s i * s j * s i) * (s j * s i * s j)⁻¹) ∨
    (∃ i j : Fin (d - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
      r = (s i * s j) * (s j * s i)⁻¹)}

private def reflectionUnit {d : Nat} (i : Fin (d - 1)) : (Quotient K d)ˣ :=
  ⟨reflection K i, reflection K i,
    by simpa only [pow_two] using reflection_sq K (d := d) i,
    by simpa only [pow_two] using reflection_sq K (d := d) i⟩

private theorem lift_reflection_relators {d : Nat} (r : FreeGroup (Fin (d - 1)))
    (hr : r ∈ coxeterRelators d) :
    FreeGroup.lift (reflectionUnit K (d := d)) r = 1 := by
  rcases hr with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
  · simp only [map_pow, FreeGroup.lift_apply_of]
    exact Units.ext (reflection_sq K i)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exact Units.ext (reflection_braid K i j hij)
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
    exact Units.ext (reflection_far_commute K i j hij).eq

private theorem coxeterPresentation (d : Nat) :
    ∃ e : PresentedGroup (coxeterRelators d) ≃* Equiv.Perm (Fin d),
      ∀ i : Fin (d - 1), e (PresentedGroup.of i) = Equiv.swap (lo i) (hi i) :=
  SymmetricGroupCoxeterPresentation d

/- The native Coxeter connector supplies [F1] of the portal, as used in steps
   1.2 and 1.4. To implement independence of the chosen word in lines 63–66,
   lift the reflection units through the very same word presentation.
   The group map therefore uses only the three group relators. PBW remains
   the separate independence argument for the ordered basis (steps 2–4).

   MathOverflow 469530, “Some further observations”, proposes reducing modulo
   the symmetric ideal using e_T f e_S = 0 for symmetric f. Manuscript §4
   computes the nonzero identity-permutation coefficient (x₁ - 2x₂ + x₃)/18
   in the top symbol of e_column x₁ e_hook. Multiplication by the central
   x₁ + x₂ + x₃ preserves its nonvanishing by PBW. The quotient here is by
   the two-sided span of the displayed presentation relators. -/
noncomputable def permutation (d : Nat) : Equiv.Perm (Fin d) →* Quotient K d :=
  (Units.coeHom _).comp
    ((PresentedGroup.toGroup (lift_reflection_relators K (d := d))).comp
      (Classical.choose (coxeterPresentation d)).symm.toMonoidHom)

@[simp] theorem permutation_adjacent (d : Nat) (i : Fin (d - 1)) :
    permutation K d (Equiv.swap (lo i) (hi i)) = reflection K i := by
  let e := Classical.choose (coxeterPresentation d)
  have h : e (PresentedGroup.of i) = Equiv.swap (lo i) (hi i) :=
    Classical.choose_spec (coxeterPresentation d) i
  change (↑(PresentedGroup.toGroup (lift_reflection_relators K (d := d))
    (e.symm (Equiv.swap (lo i) (hi i)))) : Quotient K d) = reflection K i
  rw [← h, e.symm_apply_apply, PresentedGroup.toGroup.of]
  rfl

noncomputable def groupAlgebra (d : Nat) :
    MonoidAlgebra K (Equiv.Perm (Fin d)) →ₐ[K] Quotient K d :=
  MonoidAlgebra.lift K _ _ (permutation K d)

@[simp] theorem groupAlgebra_single (d : Nat) (w : Equiv.Perm (Fin d)) (c : K) :
    groupAlgebra K d (MonoidAlgebra.single w c) = c • permutation K d w :=
  MonoidAlgebra.lift_single _ _ _

end DegenerateAffineHeckeAlgebra

noncomputable def DegenerateAffineHeckeAlgebra : (
∀ d : Nat,
  let G := Sum (Fin d) (Fin (d - 1))
  let F := FreeAlgebra Complex G
  Sigma fun I : TwoSidedIdeal F =>
    Prod (AlgHom Complex F (RingCon.Quotient (TwoSidedIdeal.ringCon I)))
      (Prod (Module.Basis (FreeMonoid G) Complex F)
        (∀ (A : Type*) [Semiring A] [Algebra Complex A] (f : G → A),
          Unique { φ : AlgHom Complex F A //
            ∀ g : G, φ (FreeAlgebra.ι Complex g) = f g }))
) :=
(fun d =>
  let G := Sum (Fin d) (Fin (d - 1))
  let F := FreeAlgebra Complex G
  let x : Fin d → F := fun i => FreeAlgebra.ι Complex (Sum.inl i : G)
  let s : Fin (d - 1) → F := fun i => FreeAlgebra.ι Complex (Sum.inr i : G)
  let lo : Fin (d - 1) → Fin d :=
    fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩
  let hi : Fin (d - 1) → Fin d :=
    fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  let relators : Set F :=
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
  ⟨I, RingCon.mkₐ Complex (TwoSidedIdeal.ringCon I),
    FreeAlgebra.basisFreeMonoid Complex G,
    fun _ _ _ f =>
      { default := ⟨FreeAlgebra.lift Complex f, FreeAlgebra.lift_ι_apply f⟩
        uniq := fun φ => Subtype.ext
          ((FreeAlgebra.lift_unique f φ.val).mp (funext φ.property)) }⟩)
