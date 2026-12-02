import Proofs.DegenerateAffineHeckeAlgebra
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
noncomputable section

namespace CoinvariantModel

open scoped BigOperators

abbrev P := MvPolynomial (Fin 4) Complex
abbrev z : Fin 4 → P := MvPolynomial.X
abbrev elementary (i : Fin 4) : P := MvPolynomial.esymm (Fin 4) Complex (i.val + 1)
abbrev I : Ideal P := Ideal.span (Set.range elementary)
abbrev V := P ⧸ I
abbrev q : P →ₐ[Complex] V := Ideal.Quotient.mkₐ Complex I

def exponents : Fin 24 ≃ (Fin 2 × Fin 3 × Fin 4) :=
  Equiv.trans (Equiv.symm (finProdFinEquiv : (Fin 2 × Fin 12) ≃ Fin 24))
    (Equiv.prodCongr (Equiv.refl (Fin 2))
      (Equiv.symm (finProdFinEquiv : (Fin 3 × Fin 4) ≃ Fin 12)))

def artin {A : Type*} [Monoid A] (x y w : A) (k : Fin 24) : A :=
  let (a, b, c) := exponents k
  x ^ a.val * y ^ b.val * w ^ c.val

abbrev monomial (k : Fin 24) : P := artin (z 1) (z 2) (z 3) k

abbrev swap (i : Fin 3) : Equiv.Perm (Fin 4) :=
  Equiv.swap (Fin.castSucc i) (Fin.succ i)

abbrev σ (i : Fin 3) : P →ₐ[Complex] P := MvPolynomial.rename (swap i)
abbrev gap (i : Fin 3) : P := z (Fin.castSucc i) - z (Fin.succ i)

private theorem gap_ne (i : Fin 3) : gap i ≠ 0 := by
  intro h
  have e := congrArg Fin.val (MvPolynomial.X_injective (sub_eq_zero.mp h))
  simp at e

private theorem difference_dvd (i : Fin 3) (f : P) : gap i ∣ f - σ i f := by
  have variable_dvd (j : Fin 4) : gap i ∣ z j - σ i (z j) := by
    rw [MvPolynomial.rename_X]
    by_cases hlo : j = Fin.castSucc i
    · subst j
      rw [Equiv.swap_apply_left]
    by_cases hhi : j = Fin.succ i
    · subst j
      rw [Equiv.swap_apply_right, ← neg_sub]
      exact dvd_neg.mpr dvd_rfl
    rw [Equiv.swap_apply_of_ne_of_ne hlo hhi, sub_self]
    exact dvd_zero _
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.rename_C, sub_self]
    exact dvd_zero _
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | mul_X f j hf =>
    rw [map_mul, show f * z j - σ i f * σ i (z j) =
      (f - σ i f) * z j + σ i f * (z j - σ i (z j)) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hf _) (dvd_mul_of_dvd_right (variable_dvd j) _)

private theorem cancel_gap (i : Fin 3) {a b : P} (h : gap i * a = gap i * b) : a = b :=
  mul_left_cancel₀ (gap_ne i) h

def divided (i : Fin 3) : Module.End Complex P where
  toFun f := (difference_dvd i f).choose
  map_add' f g := by
    apply cancel_gap i
    rw [mul_add, ← (difference_dvd i f).choose_spec, ← (difference_dvd i g).choose_spec,
      ← (difference_dvd i (f + g)).choose_spec, map_add, add_sub_add_comm]
  map_smul' c f := by
    apply cancel_gap i
    change gap i * (difference_dvd i (c • f)).choose =
      gap i * (c • (difference_dvd i f).choose)
    rw [mul_smul_comm, ← (difference_dvd i (c • f)).choose_spec,
      ← (difference_dvd i f).choose_spec, map_smul, smul_sub]

theorem divided_spec (i : Fin 3) (f : P) : gap i * divided i f = f - σ i f :=
  (difference_dvd i f).choose_spec.symm

private theorem divided_mul (i : Fin 3) (f g : P) :
    divided i (f * g) = divided i f * g + σ i f * divided i g := by
  apply cancel_gap i
  rw [divided_spec, map_mul, mul_add, ← mul_assoc, divided_spec,
    mul_left_comm (gap i), divided_spec]
  ring

def τ (i : Fin 3) : Module.End Complex P := (σ i).toLinearMap + divided i

private theorem sigma_elementary (i : Fin 3) (j : Fin 4) :
    σ i (elementary j) = elementary j :=
  MvPolynomial.esymm_isSymmetric _ _ _ (swap i)

private theorem stable (i : Fin 3) (f : P) (hf : f ∈ I) :
    σ i f ∈ I ∧ divided i f ∈ I := by
  change f ∈ Submodule.span P (Set.range elementary) at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨j, rfl⟩
    have hz : divided i (elementary j) = 0 := by
      apply cancel_gap i
      rw [divided_spec, sigma_elementary, sub_self, mul_zero]
    rw [sigma_elementary, hz]
    exact ⟨Ideal.subset_span (Set.mem_range_self j), I.zero_mem⟩
  | zero => simp
  | add f g _ _ hf hg =>
    simpa only [map_add] using ⟨I.add_mem hf.1 hg.1, I.add_mem hf.2 hg.2⟩
  | smul c f hf h =>
    change σ i (c * f) ∈ I ∧ divided i (c * f) ∈ I
    rw [map_mul, divided_mul]
    exact ⟨I.mul_mem_left _ h.1, I.add_mem
      (I.mul_mem_left _ hf) (I.mul_mem_left _ h.2)⟩

private theorem τ_stable (i : Fin 3) (f : P) (hf : f ∈ I) : τ i f ∈ I :=
  I.add_mem (stable i f hf).1 (stable i f hf).2
/- Lemma 2, first paragraph. These are the four coefficients of the
   complete-homogeneous generating identity, expanded in four variables. -/
private theorem esymm_expanded :
    ∀ j : Fin 4, elementary j =
      [(z 0 + z 1 + z 2 + z 3), (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3), (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3), (z 0 * z 1 * z 2 * z 3)][j.val]! := by
  intro j
  fin_cases j
  · change MvPolynomial.esymm (Fin 4) Complex 1 = z 0 + z 1 + z 2 + z 3
    unfold MvPolynomial.esymm
    rw [show Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)) = {{0}, {1}, {2}, {3}} by decide]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.prod_singleton]
    ring
  · change MvPolynomial.esymm (Fin 4) Complex 2 = z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3
    unfold MvPolynomial.esymm
    rw [show Finset.powersetCard 2 (Finset.univ : Finset (Fin 4)) = {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} by decide]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  · change MvPolynomial.esymm (Fin 4) Complex 3 = z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3
    unfold MvPolynomial.esymm
    rw [show Finset.powersetCard 3 (Finset.univ : Finset (Fin 4)) = {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} by decide]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.prod_insert, Finset.prod_singleton]
    ring
  · change MvPolynomial.esymm (Fin 4) Complex 4 = z 0 * z 1 * z 2 * z 3
    unfold MvPolynomial.esymm
    rw [show Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {{0, 1, 2, 3}} by decide]
    simp (disch := decide) only [Finset.sum_singleton,
      Finset.prod_insert, Finset.prod_singleton]
    ring


private def g (i : Fin 4) : P :=
  [(z 0 + z 1 + z 2 + z 3),
   (z 1 ^ 2 + z 1 * z 2 + z 1 * z 3 + z 2 ^ 2 + z 2 * z 3 + z 3 ^ 2),
   (z 2 ^ 3 + z 2 ^ 2 * z 3 + z 2 * z 3 ^ 2 + z 3 ^ 3),
   (z 3 ^ 4)][i.val]!

private theorem g₁ : g 0 = elementary 0 := by
  rw [esymm_expanded]
  rfl

private theorem g₂ :
    g 1 = (z 1 + z 2 + z 3) * elementary 0 - elementary 1 := by
  rw [esymm_expanded 0, esymm_expanded 1]
  change z 1 ^ 2 + z 1 * z 2 + z 1 * z 3 + z 2 ^ 2 + z 2 * z 3 + z 3 ^ 2 =
    (z 1 + z 2 + z 3) * (z 0 + z 1 + z 2 + z 3) -
      (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3)
  ring

private theorem g₃ : g 2 =
    (z 2 ^ 2 + z 2 * z 3 + z 3 ^ 2) * elementary 0 -
      (z 2 + z 3) * elementary 1 + elementary 2 := by
  rw [esymm_expanded 0, esymm_expanded 1, esymm_expanded 2]
  change z 2 ^ 3 + z 2 ^ 2 * z 3 + z 2 * z 3 ^ 2 + z 3 ^ 3 =
    (z 2 ^ 2 + z 2 * z 3 + z 3 ^ 2) * (z 0 + z 1 + z 2 + z 3) -
      (z 2 + z 3) * (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3) +
      (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3)
  ring

private theorem g₄ : g 3 =
    z 3 ^ 3 * elementary 0 - z 3 ^ 2 * elementary 1 +
      z 3 * elementary 2 - elementary 3 := by
  rw [esymm_expanded 0, esymm_expanded 1, esymm_expanded 2, esymm_expanded 3]
  change z 3 ^ 4 =
    z 3 ^ 3 * (z 0 + z 1 + z 2 + z 3) -
      z 3 ^ 2 * (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3) +
      z 3 * (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3) -
      z 0 * z 1 * z 2 * z 3
  ring

/- Successively solving for e₁ through e₄ gives the reverse inclusion.
   Each step only uses elementary polynomials solved for in earlier steps. -/
private theorem triangular_ideal_eq : Ideal.span (Set.range g) = I := by
  let J := Ideal.span (Set.range g)
  have e_mem (i : Fin 4) : elementary i ∈ I := Ideal.subset_span (Set.mem_range_self i)
  have g_mem (i : Fin 4) : g i ∈ J := Ideal.subset_span (Set.mem_range_self i)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · rw [g₁]
      exact e_mem 0
    · rw [g₂]
      exact I.sub_mem (I.mul_mem_left _ (e_mem 0)) (e_mem 1)
    · rw [g₃]
      exact I.add_mem (I.sub_mem (I.mul_mem_left _ (e_mem 0)) (I.mul_mem_left _ (e_mem 1))) (e_mem 2)
    · rw [g₄]
      exact I.sub_mem (I.add_mem (I.sub_mem (I.mul_mem_left _ (e_mem 0))
        (I.mul_mem_left _ (e_mem 1))) (I.mul_mem_left _ (e_mem 2))) (e_mem 3)
  · have e0 : elementary 0 ∈ J := g₁ ▸ g_mem 0
    have e1 : elementary 1 ∈ J := by
      rw [show elementary 1 = (z 1 + z 2 + z 3) * elementary 0 - g 1 by rw [g₂]; ring]
      exact J.sub_mem (J.mul_mem_left _ e0) (g_mem 1)
    have e2 : elementary 2 ∈ J := by
      rw [show elementary 2 = g 2 - ((z 2 ^ 2 + z 2 * z 3 + z 3 ^ 2) * elementary 0 -
        (z 2 + z 3) * elementary 1) by rw [g₃]; ring]
      exact J.sub_mem (g_mem 2) (J.sub_mem (J.mul_mem_left _ e0) (J.mul_mem_left _ e1))
    have e3 : elementary 3 ∈ J := by
      rw [show elementary 3 = z 3 ^ 3 * elementary 0 - z 3 ^ 2 * elementary 1 +
        z 3 * elementary 2 - g 3 by rw [g₄]; ring]
      exact J.sub_mem (J.add_mem (J.sub_mem (J.mul_mem_left _ e0) (J.mul_mem_left _ e1))
        (J.mul_mem_left _ e2)) (g_mem 3)
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3

abbrev u (j : Fin 4) : V := q (z j)

private theorem quotient_triangular :
    (u 0 + u 1 + u 2 + u 3 = 0) ∧
    (u 1 ^ 2 + u 1 * u 2 + u 1 * u 3 + u 2 ^ 2 + u 2 * u 3 + u 3 ^ 2 = 0) ∧
    (u 2 ^ 3 + u 2 ^ 2 * u 3 + u 2 * u 3 ^ 2 + u 3 ^ 3 = 0) ∧
    (u 3 ^ 4 = 0) := by
  have hg (i : Fin 4) : q (g i) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [← triangular_ideal_eq]
    exact Ideal.subset_span (Set.mem_range_self i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hg 0
    change q (z 0 + z 1 + z 2 + z 3) = 0 at h
    simpa only [map_add] using h
  · have h := hg 1
    change q (z 1 ^ 2 + z 1 * z 2 + z 1 * z 3 + z 2 ^ 2 + z 2 * z 3 + z 3 ^ 2) = 0 at h
    simpa only [map_add, map_mul, map_pow] using h
  · have h := hg 2
    change q (z 2 ^ 3 + z 2 ^ 2 * z 3 + z 2 * z 3 ^ 2 + z 3 ^ 3) = 0 at h
    simpa only [map_add, map_mul, map_pow] using h
  · have h := hg 3
    change q (z 3 ^ 4) = 0 at h
    simpa only [map_pow] using h
end CoinvariantModel
