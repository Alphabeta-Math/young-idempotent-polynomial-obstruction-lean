import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Proofs.DegenerateAffineHeckeAlgebra

set_option maxHeartbeats 2000000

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
  rw [esymm_expanded 0]
  change z 0 + z 1 + z 2 + z 3 = z 0 + z 1 + z 2 + z 3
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
    · change g 0 ∈ I
      rw [g₁]
      exact e_mem 0
    · change g 1 ∈ I
      rw [g₂]
      exact I.sub_mem (I.mul_mem_left _ (e_mem 0)) (e_mem 1)
    · change g 2 ∈ I
      rw [g₃]
      exact I.add_mem (I.sub_mem (I.mul_mem_left _ (e_mem 0)) (I.mul_mem_left _ (e_mem 1))) (e_mem 2)
    · change g 3 ∈ I
      rw [g₄]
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

/- Sparse integral columns, in the lexicographic order of (11).
   The reductions and divided differences below verify each coefficient;
   the raw generators are used as input data for these Lean checks. -/
abbrev Column := List (Fin 24 × ℤ)

def dotColumn (i : Fin 4) (k : Fin 24) : Column :=
  match i.val, k.val with
  | 0, 0 => [(1, -1), (4, -1), (12, -1)]
  | 0, 1 => [(2, -1), (5, -1), (13, -1)]
  | 0, 2 => [(3, -1), (6, -1), (14, -1)]
  | 0, 3 => [(7, -1), (15, -1)]
  | 0, 4 => [(5, -1), (8, -1), (16, -1)]
  | 0, 5 => [(6, -1), (9, -1), (17, -1)]
  | 0, 6 => [(7, -1), (10, -1), (18, -1)]
  | 0, 7 => [(11, -1), (19, -1)]
  | 0, 8 => [(3, 1), (6, 1), (20, -1)]
  | 0, 9 => [(7, 1), (21, -1)]
  | 0, 10 => [(22, -1)]
  | 0, 11 => [(23, -1)]
  | 0, 12 => [(2, 1), (5, 1), (8, 1)]
  | 0, 13 => [(3, 1), (6, 1), (9, 1)]
  | 0, 14 => [(7, 1), (10, 1)]
  | 0, 15 => [(11, 1)]
  | 0, 16 => [(3, -1)]
  | 0, 20 => [(7, -1)]
  | 1, 0 => [(12, 1)]
  | 1, 1 => [(13, 1)]
  | 1, 2 => [(14, 1)]
  | 1, 3 => [(15, 1)]
  | 1, 4 => [(16, 1)]
  | 1, 5 => [(17, 1)]
  | 1, 6 => [(18, 1)]
  | 1, 7 => [(19, 1)]
  | 1, 8 => [(20, 1)]
  | 1, 9 => [(21, 1)]
  | 1, 10 => [(22, 1)]
  | 1, 11 => [(23, 1)]
  | 1, 12 => [(2, -1), (5, -1), (8, -1), (13, -1), (16, -1)]
  | 1, 13 => [(3, -1), (6, -1), (9, -1), (14, -1), (17, -1)]
  | 1, 14 => [(7, -1), (10, -1), (15, -1), (18, -1)]
  | 1, 15 => [(11, -1), (19, -1)]
  | 1, 16 => [(3, 1), (17, -1), (20, -1)]
  | 1, 17 => [(18, -1), (21, -1)]
  | 1, 18 => [(19, -1), (22, -1)]
  | 1, 19 => [(23, -1)]
  | 1, 20 => [(7, 1), (15, 1), (18, 1)]
  | 1, 21 => [(19, 1)]
  | 2, 0 => [(4, 1)]
  | 2, 1 => [(5, 1)]
  | 2, 2 => [(6, 1)]
  | 2, 3 => [(7, 1)]
  | 2, 4 => [(8, 1)]
  | 2, 5 => [(9, 1)]
  | 2, 6 => [(10, 1)]
  | 2, 7 => [(11, 1)]
  | 2, 8 => [(3, -1), (6, -1), (9, -1)]
  | 2, 9 => [(7, -1), (10, -1)]
  | 2, 10 => [(11, -1)]
  | 2, 12 => [(16, 1)]
  | 2, 13 => [(17, 1)]
  | 2, 14 => [(18, 1)]
  | 2, 15 => [(19, 1)]
  | 2, 16 => [(20, 1)]
  | 2, 17 => [(21, 1)]
  | 2, 18 => [(22, 1)]
  | 2, 19 => [(23, 1)]
  | 2, 20 => [(15, -1), (18, -1), (21, -1)]
  | 2, 21 => [(19, -1), (22, -1)]
  | 2, 22 => [(23, -1)]
  | 3, 0 => [(1, 1)]
  | 3, 1 => [(2, 1)]
  | 3, 2 => [(3, 1)]
  | 3, 4 => [(5, 1)]
  | 3, 5 => [(6, 1)]
  | 3, 6 => [(7, 1)]
  | 3, 8 => [(9, 1)]
  | 3, 9 => [(10, 1)]
  | 3, 10 => [(11, 1)]
  | 3, 12 => [(13, 1)]
  | 3, 13 => [(14, 1)]
  | 3, 14 => [(15, 1)]
  | 3, 16 => [(17, 1)]
  | 3, 17 => [(18, 1)]
  | 3, 18 => [(19, 1)]
  | 3, 20 => [(21, 1)]
  | 3, 21 => [(22, 1)]
  | 3, 22 => [(23, 1)]
  | _, _ => []

def reflectionColumn (i : Fin 3) (k : Fin 24) : Column :=
  match i.val, k.val with
  | 0, 0 => [(0, 1)]
  | 0, 1 => [(1, 1)]
  | 0, 2 => [(2, 1)]
  | 0, 3 => [(3, 1)]
  | 0, 4 => [(4, 1)]
  | 0, 5 => [(5, 1)]
  | 0, 6 => [(6, 1)]
  | 0, 7 => [(7, 1)]
  | 0, 8 => [(8, 1)]
  | 0, 9 => [(9, 1)]
  | 0, 10 => [(10, 1)]
  | 0, 11 => [(11, 1)]
  | 0, 12 => [(0, -1), (1, -1), (4, -1), (12, -1)]
  | 0, 13 => [(1, -1), (2, -1), (5, -1), (13, -1)]
  | 0, 14 => [(2, -1), (3, -1), (6, -1), (14, -1)]
  | 0, 15 => [(3, -1), (7, -1), (15, -1)]
  | 0, 16 => [(4, -1), (5, -1), (8, -1), (16, -1)]
  | 0, 17 => [(5, -1), (6, -1), (9, -1), (17, -1)]
  | 0, 18 => [(6, -1), (7, -1), (10, -1), (18, -1)]
  | 0, 19 => [(7, -1), (11, -1), (19, -1)]
  | 0, 20 => [(3, 1), (6, 1), (8, -1), (20, -1)]
  | 0, 21 => [(7, 1), (9, -1), (21, -1)]
  | 0, 22 => [(10, -1), (22, -1)]
  | 0, 23 => [(11, -1), (23, -1)]
  | 1, 0 => [(0, 1)]
  | 1, 1 => [(1, 1)]
  | 1, 2 => [(2, 1)]
  | 1, 3 => [(3, 1)]
  | 1, 4 => [(0, -1), (12, 1)]
  | 1, 5 => [(1, -1), (13, 1)]
  | 1, 6 => [(2, -1), (14, 1)]
  | 1, 7 => [(3, -1), (15, 1)]
  | 1, 8 => [(2, -1), (4, -1), (5, -1), (8, -1), (12, -1), (13, -1), (16, -1)]
  | 1, 9 => [(3, -1), (5, -1), (6, -1), (9, -1), (13, -1), (14, -1), (17, -1)]
  | 1, 10 => [(6, -1), (7, -1), (10, -1), (14, -1), (15, -1), (18, -1)]
  | 1, 11 => [(7, -1), (11, -1), (15, -1), (19, -1)]
  | 1, 12 => [(0, 1), (4, 1)]
  | 1, 13 => [(1, 1), (5, 1)]
  | 1, 14 => [(2, 1), (6, 1)]
  | 1, 15 => [(3, 1), (7, 1)]
  | 1, 16 => [(16, 1)]
  | 1, 17 => [(17, 1)]
  | 1, 18 => [(18, 1)]
  | 1, 19 => [(19, 1)]
  | 1, 20 => [(3, 1), (16, -1), (17, -1), (20, -1)]
  | 1, 21 => [(17, -1), (18, -1), (21, -1)]
  | 1, 22 => [(18, -1), (19, -1), (22, -1)]
  | 1, 23 => [(19, -1), (23, -1)]
  | 2, 0 => [(0, 1)]
  | 2, 1 => [(0, -1), (4, 1)]
  | 2, 2 => [(1, -1), (4, -1), (8, 1)]
  | 2, 3 => [(2, -1), (3, -1), (5, -1), (6, -1), (8, -1), (9, -1)]
  | 2, 4 => [(0, 1), (1, 1)]
  | 2, 5 => [(5, 1)]
  | 2, 6 => [(5, -1), (9, 1)]
  | 2, 7 => [(6, -1), (7, -1), (9, -1), (10, -1)]
  | 2, 8 => [(1, 1), (2, 1), (4, 1)]
  | 2, 9 => [(5, 1), (6, 1)]
  | 2, 10 => [(10, 1)]
  | 2, 11 => [(10, -1), (11, -1)]
  | 2, 12 => [(12, 1)]
  | 2, 13 => [(12, -1), (16, 1)]
  | 2, 14 => [(13, -1), (16, -1), (20, 1)]
  | 2, 15 => [(14, -1), (15, -1), (17, -1), (18, -1), (20, -1), (21, -1)]
  | 2, 16 => [(12, 1), (13, 1)]
  | 2, 17 => [(17, 1)]
  | 2, 18 => [(17, -1), (21, 1)]
  | 2, 19 => [(18, -1), (19, -1), (21, -1), (22, -1)]
  | 2, 20 => [(13, 1), (14, 1), (16, 1)]
  | 2, 21 => [(17, 1), (18, 1)]
  | 2, 22 => [(22, 1)]
  | 2, 23 => [(22, -1), (23, -1)]
  | _, _ => []


private def combination {M : Type*} [AddCommGroup M] (v : Fin 24 → M) :
    Column → M
  | [] => 0
  | (k, c) :: xs => c • v k + combination v xs

def coefficients (xs : Column) (k : Fin 24) : ℤ :=
  combination (fun l => if k = l then 1 else 0) xs

private theorem combination_eq_sum {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (xs : Column) :
    combination v xs = ∑ k, coefficients xs k • v k := by
  induction xs with
  | nil => simp [combination, coefficients]
  | cons p xs ih =>
    obtain ⟨l, c⟩ := p
    change c • v l + combination v xs =
      ∑ k, ((c • (if k = l then 1 else 0) : ℤ) + coefficients xs k) • v k
    rw [ih]
    simp [ite_smul, add_zsmul, Finset.sum_add_distrib]

abbrev bvec (k : Fin 24) : V := q (monomial k)

/- Each multiplication column is checked by reducing its monomial by (19).
   These certificates verify explicit multiples of the four triangular
   relations in the actual quotient, with complex coefficients. -/
private theorem sigma_artin (i : Fin 3) (k : Fin 24) :
    σ i (monomial k) = artin (z (swap i 1)) (z (swap i 2)) (z (swap i 3)) k := by
  simp only [artin, map_mul, map_pow, MvPolynomial.rename_X]

private theorem τ_artin (i : Fin 3) (k : Fin 24) (sf df : P)
    (hs : artin (z (swap i 1)) (z (swap i 2)) (z (swap i 3)) k = sf)
    (hd : gap i * df = monomial k - sf) : τ i (monomial k) = sf + df := by
  have hσ : σ i (monomial k) = sf := (sigma_artin i k).trans hs
  have hdd : divided i (monomial k) = df := by
    apply cancel_gap i
    rw [divided_spec, hσ, hd]
  simp only [τ, LinearMap.add_apply, AlgHom.toLinearMap_apply, hσ, hdd]

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem dot_column_0 (k : Fin 24) :
    u 0 * bvec k = combination bvec (dotColumn 0 k) := by
  obtain ⟨g1, g2, g3, g4⟩ := quotient_triangular
  fin_cases k
  · change u 0 * bvec 0 = combination bvec (dotColumn 0 0)
    rw [show dotColumn 0 0 = [(1, -1), (4, -1), (12, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (1) * g1
  · change u 0 * bvec 1 = combination bvec (dotColumn 0 1)
    rw [show dotColumn 0 1 = [(2, -1), (5, -1), (13, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3) * g1
  · change u 0 * bvec 2 = combination bvec (dotColumn 0 2)
    rw [show dotColumn 0 2 = [(3, -1), (6, -1), (14, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 2) * g1
  · change u 0 * bvec 3 = combination bvec (dotColumn 0 3)
    rw [show dotColumn 0 3 = [(7, -1), (15, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 3) * g1 + (-(1)) * g4
  · change u 0 * bvec 4 = combination bvec (dotColumn 0 4)
    rw [show dotColumn 0 4 = [(5, -1), (8, -1), (16, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2) * g1
  · change u 0 * bvec 5 = combination bvec (dotColumn 0 5)
    rw [show dotColumn 0 5 = [(6, -1), (9, -1), (17, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3) * g1
  · change u 0 * bvec 6 = combination bvec (dotColumn 0 6)
    rw [show dotColumn 0 6 = [(7, -1), (10, -1), (18, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3 ^ 2) * g1
  · change u 0 * bvec 7 = combination bvec (dotColumn 0 7)
    rw [show dotColumn 0 7 = [(11, -1), (19, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3 ^ 3) * g1 + (-(u 2)) * g4
  · change u 0 * bvec 8 = combination bvec (dotColumn 0 8)
    rw [show dotColumn 0 8 = [(3, 1), (6, 1), (20, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2) * g1 + (-(1)) * g3
  · change u 0 * bvec 9 = combination bvec (dotColumn 0 9)
    rw [show dotColumn 0 9 = [(7, 1), (21, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3) * g1 + (-(u 3)) * g3 + (1) * g4
  · change u 0 * bvec 10 = combination bvec (dotColumn 0 10)
    rw [show dotColumn 0 10 = [(22, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3 ^ 2) * g1 + (-(u 3 ^ 2)) * g3 + (u 2 + u 3) * g4
  · change u 0 * bvec 11 = combination bvec (dotColumn 0 11)
    rw [show dotColumn 0 11 = [(23, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3 ^ 3) * g1 + (-(u 3 ^ 3)) * g3 + (u 2 * u 3 + u 3 ^ 2) * g4
  · change u 0 * bvec 12 = combination bvec (dotColumn 0 12)
    rw [show dotColumn 0 12 = [(2, 1), (5, 1), (8, 1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1) * g1 + (-(1)) * g2
  · change u 0 * bvec 13 = combination bvec (dotColumn 0 13)
    rw [show dotColumn 0 13 = [(3, 1), (6, 1), (9, 1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 3) * g1 + (-(u 3)) * g2
  · change u 0 * bvec 14 = combination bvec (dotColumn 0 14)
    rw [show dotColumn 0 14 = [(7, 1), (10, 1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 3 ^ 2) * g1 + (-(u 3 ^ 2)) * g2 + (1) * g4
  · change u 0 * bvec 15 = combination bvec (dotColumn 0 15)
    rw [show dotColumn 0 15 = [(11, 1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 3 ^ 3) * g1 + (-(u 3 ^ 3)) * g2 + (u 2 + u 3) * g4
  · change u 0 * bvec 16 = combination bvec (dotColumn 0 16)
    rw [show dotColumn 0 16 = [(3, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2) * g1 + (-(u 2)) * g2 + (1) * g3
  · change u 0 * bvec 17 = combination bvec (dotColumn 0 17)
    rw [show dotColumn 0 17 = [] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2 * u 3) * g1 + (-(u 2 * u 3)) * g2 + (u 3) * g3 + (-(1)) * g4
  · change u 0 * bvec 18 = combination bvec (dotColumn 0 18)
    rw [show dotColumn 0 18 = [] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2 * u 3 ^ 2) * g1 + (-(u 2 * u 3 ^ 2)) * g2 + (u 3 ^ 2) * g3 + (-(u 3)) * g4
  · change u 0 * bvec 19 = combination bvec (dotColumn 0 19)
    rw [show dotColumn 0 19 = [] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2 * u 3 ^ 3) * g1 + (-(u 2 * u 3 ^ 3)) * g2 + (u 3 ^ 3) * g3 + (-(u 3 ^ 2)) * g4
  · change u 0 * bvec 20 = combination bvec (dotColumn 0 20)
    rw [show dotColumn 0 20 = [(7, -1)] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2 ^ 2) * g1 + (-(u 2 ^ 2)) * g2 + (u 2) * g3
  · change u 0 * bvec 21 = combination bvec (dotColumn 0 21)
    rw [show dotColumn 0 21 = [] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2 ^ 2 * u 3) * g1 + (-(u 2 ^ 2 * u 3)) * g2 + (u 2 * u 3) * g3 + (-(u 2)) * g4
  · change u 0 * bvec 22 = combination bvec (dotColumn 0 22)
    rw [show dotColumn 0 22 = [] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2 ^ 2 * u 3 ^ 2) * g1 + (-(u 2 ^ 2 * u 3 ^ 2)) * g2 + (u 2 * u 3 ^ 2) * g3 + (-(u 2 * u 3)) * g4
  · change u 0 * bvec 23 = combination bvec (dotColumn 0 23)
    rw [show dotColumn 0 23 = [] from rfl]
    simp only [combination, add_zero]
    change u 0 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2 ^ 2 * u 3 ^ 3) * g1 + (-(u 2 ^ 2 * u 3 ^ 3)) * g2 + (u 2 * u 3 ^ 3) * g3 + (-(u 2 * u 3 ^ 2)) * g4

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem dot_column_1 (k : Fin 24) :
    u 1 * bvec k = combination bvec (dotColumn 1 k) := by
  obtain ⟨g1, g2, g3, g4⟩ := quotient_triangular
  fin_cases k
  · change u 1 * bvec 0 = combination bvec (dotColumn 1 0)
    rw [show dotColumn 1 0 = [(12, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 1 = combination bvec (dotColumn 1 1)
    rw [show dotColumn 1 1 = [(13, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 2 = combination bvec (dotColumn 1 2)
    rw [show dotColumn 1 2 = [(14, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 3 = combination bvec (dotColumn 1 3)
    rw [show dotColumn 1 3 = [(15, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 4 = combination bvec (dotColumn 1 4)
    rw [show dotColumn 1 4 = [(16, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 5 = combination bvec (dotColumn 1 5)
    rw [show dotColumn 1 5 = [(17, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 6 = combination bvec (dotColumn 1 6)
    rw [show dotColumn 1 6 = [(18, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 7 = combination bvec (dotColumn 1 7)
    rw [show dotColumn 1 7 = [(19, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 8 = combination bvec (dotColumn 1 8)
    rw [show dotColumn 1 8 = [(20, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 9 = combination bvec (dotColumn 1 9)
    rw [show dotColumn 1 9 = [(21, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 10 = combination bvec (dotColumn 1 10)
    rw [show dotColumn 1 10 = [(22, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 11 = combination bvec (dotColumn 1 11)
    rw [show dotColumn 1 11 = [(23, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 1 * bvec 12 = combination bvec (dotColumn 1 12)
    rw [show dotColumn 1 12 = [(2, -1), (5, -1), (8, -1), (13, -1), (16, -1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (1) * g2
  · change u 1 * bvec 13 = combination bvec (dotColumn 1 13)
    rw [show dotColumn 1 13 = [(3, -1), (6, -1), (9, -1), (14, -1), (17, -1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3) * g2
  · change u 1 * bvec 14 = combination bvec (dotColumn 1 14)
    rw [show dotColumn 1 14 = [(7, -1), (10, -1), (15, -1), (18, -1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 2) * g2 + (-(1)) * g4
  · change u 1 * bvec 15 = combination bvec (dotColumn 1 15)
    rw [show dotColumn 1 15 = [(11, -1), (19, -1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 3) * g2 + (-(u 1) - u 2 - u 3) * g4
  · change u 1 * bvec 16 = combination bvec (dotColumn 1 16)
    rw [show dotColumn 1 16 = [(3, 1), (17, -1), (20, -1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2) * g2 + (-(1)) * g3
  · change u 1 * bvec 17 = combination bvec (dotColumn 1 17)
    rw [show dotColumn 1 17 = [(18, -1), (21, -1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3) * g2 + (-(u 3)) * g3 + (1) * g4
  · change u 1 * bvec 18 = combination bvec (dotColumn 1 18)
    rw [show dotColumn 1 18 = [(19, -1), (22, -1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3 ^ 2) * g2 + (-(u 3 ^ 2)) * g3 + (u 3) * g4
  · change u 1 * bvec 19 = combination bvec (dotColumn 1 19)
    rw [show dotColumn 1 19 = [(23, -1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3 ^ 3) * g2 + (-(u 3 ^ 3)) * g3 + (-(u 1 * u 2) + u 3 ^ 2) * g4
  · change u 1 * bvec 20 = combination bvec (dotColumn 1 20)
    rw [show dotColumn 1 20 = [(7, 1), (15, 1), (18, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2) * g2 + (-(u 1) - u 2) * g3
  · change u 1 * bvec 21 = combination bvec (dotColumn 1 21)
    rw [show dotColumn 1 21 = [(19, 1)] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3) * g2 + (-(u 1 * u 3) - u 2 * u 3) * g3 + (u 1 + u 2) * g4
  · change u 1 * bvec 22 = combination bvec (dotColumn 1 22)
    rw [show dotColumn 1 22 = [] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3 ^ 2) * g2 + (-(u 1 * u 3 ^ 2) - u 2 * u 3 ^ 2) * g3 + (u 1 * u 2 + u 1 * u 3 + u 2 * u 3) * g4
  · change u 1 * bvec 23 = combination bvec (dotColumn 1 23)
    rw [show dotColumn 1 23 = [] from rfl]
    simp only [combination, add_zero]
    change u 1 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3 ^ 3) * g2 + (-(u 1 * u 3 ^ 3) - u 2 * u 3 ^ 3) * g3 + (u 1 * u 2 * u 3 + u 1 * u 3 ^ 2 + u 2 * u 3 ^ 2) * g4

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem dot_column_2 (k : Fin 24) :
    u 2 * bvec k = combination bvec (dotColumn 2 k) := by
  obtain ⟨g1, g2, g3, g4⟩ := quotient_triangular
  fin_cases k
  · change u 2 * bvec 0 = combination bvec (dotColumn 2 0)
    rw [show dotColumn 2 0 = [(4, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 1 = combination bvec (dotColumn 2 1)
    rw [show dotColumn 2 1 = [(5, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 2 = combination bvec (dotColumn 2 2)
    rw [show dotColumn 2 2 = [(6, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 3 = combination bvec (dotColumn 2 3)
    rw [show dotColumn 2 3 = [(7, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 4 = combination bvec (dotColumn 2 4)
    rw [show dotColumn 2 4 = [(8, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 5 = combination bvec (dotColumn 2 5)
    rw [show dotColumn 2 5 = [(9, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 6 = combination bvec (dotColumn 2 6)
    rw [show dotColumn 2 6 = [(10, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 7 = combination bvec (dotColumn 2 7)
    rw [show dotColumn 2 7 = [(11, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 8 = combination bvec (dotColumn 2 8)
    rw [show dotColumn 2 8 = [(3, -1), (6, -1), (9, -1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (1) * g3
  · change u 2 * bvec 9 = combination bvec (dotColumn 2 9)
    rw [show dotColumn 2 9 = [(7, -1), (10, -1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3) * g3 + (-(1)) * g4
  · change u 2 * bvec 10 = combination bvec (dotColumn 2 10)
    rw [show dotColumn 2 10 = [(11, -1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 2) * g3 + (-(u 2) - u 3) * g4
  · change u 2 * bvec 11 = combination bvec (dotColumn 2 11)
    rw [show dotColumn 2 11 = [] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 3) * g3 + (-(u 2 ^ 2) - u 2 * u 3 - u 3 ^ 2) * g4
  · change u 2 * bvec 12 = combination bvec (dotColumn 2 12)
    rw [show dotColumn 2 12 = [(16, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 13 = combination bvec (dotColumn 2 13)
    rw [show dotColumn 2 13 = [(17, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 14 = combination bvec (dotColumn 2 14)
    rw [show dotColumn 2 14 = [(18, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 15 = combination bvec (dotColumn 2 15)
    rw [show dotColumn 2 15 = [(19, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 16 = combination bvec (dotColumn 2 16)
    rw [show dotColumn 2 16 = [(20, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 17 = combination bvec (dotColumn 2 17)
    rw [show dotColumn 2 17 = [(21, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 18 = combination bvec (dotColumn 2 18)
    rw [show dotColumn 2 18 = [(22, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 19 = combination bvec (dotColumn 2 19)
    rw [show dotColumn 2 19 = [(23, 1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 2 * bvec 20 = combination bvec (dotColumn 2 20)
    rw [show dotColumn 2 20 = [(15, -1), (18, -1), (21, -1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1) * g3
  · change u 2 * bvec 21 = combination bvec (dotColumn 2 21)
    rw [show dotColumn 2 21 = [(19, -1), (22, -1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 3) * g3 + (-(u 1)) * g4
  · change u 2 * bvec 22 = combination bvec (dotColumn 2 22)
    rw [show dotColumn 2 22 = [(23, -1)] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 3 ^ 2) * g3 + (-(u 1 * u 2) - u 1 * u 3) * g4
  · change u 2 * bvec 23 = combination bvec (dotColumn 2 23)
    rw [show dotColumn 2 23 = [] from rfl]
    simp only [combination, add_zero]
    change u 2 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 3 ^ 3) * g3 + (-(u 1 * u 2 ^ 2) - u 1 * u 2 * u 3 - u 1 * u 3 ^ 2) * g4

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem dot_column_3 (k : Fin 24) :
    u 3 * bvec k = combination bvec (dotColumn 3 k) := by
  obtain ⟨g1, g2, g3, g4⟩ := quotient_triangular
  fin_cases k
  · change u 3 * bvec 0 = combination bvec (dotColumn 3 0)
    rw [show dotColumn 3 0 = [(1, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 1 = combination bvec (dotColumn 3 1)
    rw [show dotColumn 3 1 = [(2, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 2 = combination bvec (dotColumn 3 2)
    rw [show dotColumn 3 2 = [(3, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 3 = combination bvec (dotColumn 3 3)
    rw [show dotColumn 3 3 = [] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (1) * g4
  · change u 3 * bvec 4 = combination bvec (dotColumn 3 4)
    rw [show dotColumn 3 4 = [(5, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 5 = combination bvec (dotColumn 3 5)
    rw [show dotColumn 3 5 = [(6, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 6 = combination bvec (dotColumn 3 6)
    rw [show dotColumn 3 6 = [(7, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 7 = combination bvec (dotColumn 3 7)
    rw [show dotColumn 3 7 = [] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2) * g4
  · change u 3 * bvec 8 = combination bvec (dotColumn 3 8)
    rw [show dotColumn 3 8 = [(9, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 9 = combination bvec (dotColumn 3 9)
    rw [show dotColumn 3 9 = [(10, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 10 = combination bvec (dotColumn 3 10)
    rw [show dotColumn 3 10 = [(11, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 11 = combination bvec (dotColumn 3 11)
    rw [show dotColumn 3 11 = [] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2) * g4
  · change u 3 * bvec 12 = combination bvec (dotColumn 3 12)
    rw [show dotColumn 3 12 = [(13, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 13 = combination bvec (dotColumn 3 13)
    rw [show dotColumn 3 13 = [(14, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 14 = combination bvec (dotColumn 3 14)
    rw [show dotColumn 3 14 = [(15, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 15 = combination bvec (dotColumn 3 15)
    rw [show dotColumn 3 15 = [] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1) * g4
  · change u 3 * bvec 16 = combination bvec (dotColumn 3 16)
    rw [show dotColumn 3 16 = [(17, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 17 = combination bvec (dotColumn 3 17)
    rw [show dotColumn 3 17 = [(18, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 18 = combination bvec (dotColumn 3 18)
    rw [show dotColumn 3 18 = [(19, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 19 = combination bvec (dotColumn 3 19)
    rw [show dotColumn 3 19 = [] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2) * g4
  · change u 3 * bvec 20 = combination bvec (dotColumn 3 20)
    rw [show dotColumn 3 20 = [(21, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 21 = combination bvec (dotColumn 3 21)
    rw [show dotColumn 3 21 = [(22, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 22 = combination bvec (dotColumn 3 22)
    rw [show dotColumn 3 22 = [(23, 1)] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change u 3 * bvec 23 = combination bvec (dotColumn 3 23)
    rw [show dotColumn 3 23 = [] from rfl]
    simp only [combination, add_zero]
    change u 3 * q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = 0
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 2 ^ 2) * g4

theorem dot_column (i : Fin 4) (k : Fin 24) :
    u i * bvec k = combination bvec (dotColumn i k) := by
  fin_cases i
  · exact dot_column_0 k
  · exact dot_column_1 k
  · exact dot_column_2 k
  · exact dot_column_3 k

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem reflection_column_0 (k : Fin 24) :
    q (τ 0 (monomial k)) = combination bvec (reflectionColumn 0 k) := by
  obtain ⟨g1, g2, g3, g4⟩ := quotient_triangular
  fin_cases k
  · change q (τ 0 (monomial 0)) = combination bvec (reflectionColumn 0 0)
    rw [τ_artin 0 0 (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 0 0 = [(0, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 1)) = combination bvec (reflectionColumn 0 1)
    rw [τ_artin 0 1 (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 1 = [(1, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 2)) = combination bvec (reflectionColumn 0 2)
    rw [τ_artin 0 2 (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 2 = [(2, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 3)) = combination bvec (reflectionColumn 0 3)
    rw [τ_artin 0 3 (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 3 = [(3, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 4)) = combination bvec (reflectionColumn 0 4)
    rw [τ_artin 0 4 (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 0 4 = [(4, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 5)) = combination bvec (reflectionColumn 0 5)
    rw [τ_artin 0 5 (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 5 = [(5, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 6)) = combination bvec (reflectionColumn 0 6)
    rw [τ_artin 0 6 (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 6 = [(6, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 7)) = combination bvec (reflectionColumn 0 7)
    rw [τ_artin 0 7 (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 7 = [(7, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 8)) = combination bvec (reflectionColumn 0 8)
    rw [τ_artin 0 8 (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 0 8 = [(8, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 9)) = combination bvec (reflectionColumn 0 9)
    rw [τ_artin 0 9 (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 9 = [(9, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 10)) = combination bvec (reflectionColumn 0 10)
    rw [τ_artin 0 10 (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 10 = [(10, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 11)) = combination bvec (reflectionColumn 0 11)
    rw [τ_artin 0 11 (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 11 = [(11, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 12)) = combination bvec (reflectionColumn 0 12)
    rw [τ_artin 0 12 (z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) (-(1)) rfl (by
      change (z 0 - z 1) * (-(1)) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 0 12 = [(0, -1), (1, -1), (4, -1), (12, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + (-(1))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (1) * g1
  · change q (τ 0 (monomial 13)) = combination bvec (reflectionColumn 0 13)
    rw [τ_artin 0 13 (z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) (-(z 3)) rfl (by
      change (z 0 - z 1) * (-(z 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 13 = [(1, -1), (2, -1), (5, -1), (13, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + (-(z 3))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3) * g1
  · change q (τ 0 (monomial 14)) = combination bvec (reflectionColumn 0 14)
    rw [τ_artin 0 14 (z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) (-(z 3 ^ 2)) rfl (by
      change (z 0 - z 1) * (-(z 3 ^ 2)) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 14 = [(2, -1), (3, -1), (6, -1), (14, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + (-(z 3 ^ 2))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 2) * g1
  · change q (τ 0 (monomial 15)) = combination bvec (reflectionColumn 0 15)
    rw [τ_artin 0 15 (z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) (-(z 3 ^ 3)) rfl (by
      change (z 0 - z 1) * (-(z 3 ^ 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 15 = [(3, -1), (7, -1), (15, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + (-(z 3 ^ 3))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 3) * g1 + (-(1)) * g4
  · change q (τ 0 (monomial 16)) = combination bvec (reflectionColumn 0 16)
    rw [τ_artin 0 16 (z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) (-(z 2)) rfl (by
      change (z 0 - z 1) * (-(z 2)) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 0 16 = [(4, -1), (5, -1), (8, -1), (16, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + (-(z 2))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2) * g1
  · change q (τ 0 (monomial 17)) = combination bvec (reflectionColumn 0 17)
    rw [τ_artin 0 17 (z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) (-(z 2 * z 3)) rfl (by
      change (z 0 - z 1) * (-(z 2 * z 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 17 = [(5, -1), (6, -1), (9, -1), (17, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + (-(z 2 * z 3))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3) * g1
  · change q (τ 0 (monomial 18)) = combination bvec (reflectionColumn 0 18)
    rw [τ_artin 0 18 (z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) (-(z 2 * z 3 ^ 2)) rfl (by
      change (z 0 - z 1) * (-(z 2 * z 3 ^ 2)) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 18 = [(6, -1), (7, -1), (10, -1), (18, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + (-(z 2 * z 3 ^ 2))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3 ^ 2) * g1
  · change q (τ 0 (monomial 19)) = combination bvec (reflectionColumn 0 19)
    rw [τ_artin 0 19 (z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) (-(z 2 * z 3 ^ 3)) rfl (by
      change (z 0 - z 1) * (-(z 2 * z 3 ^ 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 19 = [(7, -1), (11, -1), (19, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + (-(z 2 * z 3 ^ 3))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3 ^ 3) * g1 + (-(u 2)) * g4
  · change q (τ 0 (monomial 20)) = combination bvec (reflectionColumn 0 20)
    rw [τ_artin 0 20 (z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) (-(z 2 ^ 2)) rfl (by
      change (z 0 - z 1) * (-(z 2 ^ 2)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 0 20 = [(3, 1), (6, 1), (8, -1), (20, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + (-(z 2 ^ 2))) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2) * g1 + (-(1)) * g3
  · change q (τ 0 (monomial 21)) = combination bvec (reflectionColumn 0 21)
    rw [τ_artin 0 21 (z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) (-(z 2 ^ 2 * z 3)) rfl (by
      change (z 0 - z 1) * (-(z 2 ^ 2 * z 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 21 = [(7, 1), (9, -1), (21, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + (-(z 2 ^ 2 * z 3))) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3) * g1 + (-(u 3)) * g3 + (1) * g4
  · change q (τ 0 (monomial 22)) = combination bvec (reflectionColumn 0 22)
    rw [τ_artin 0 22 (z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) (-(z 2 ^ 2 * z 3 ^ 2)) rfl (by
      change (z 0 - z 1) * (-(z 2 ^ 2 * z 3 ^ 2)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 22 = [(10, -1), (22, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + (-(z 2 ^ 2 * z 3 ^ 2))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3 ^ 2) * g1 + (-(u 3 ^ 2)) * g3 + (u 2 + u 3) * g4
  · change q (τ 0 (monomial 23)) = combination bvec (reflectionColumn 0 23)
    rw [τ_artin 0 23 (z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) (-(z 2 ^ 2 * z 3 ^ 3)) rfl (by
      change (z 0 - z 1) * (-(z 2 ^ 2 * z 3 ^ 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 23 = [(11, -1), (23, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + (-(z 2 ^ 2 * z 3 ^ 3))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 ^ 2 * u 3 ^ 3) * g1 + (-(u 3 ^ 3)) * g3 + (u 2 * u 3 + u 3 ^ 2) * g4

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem reflection_column_1 (k : Fin 24) :
    q (τ 1 (monomial k)) = combination bvec (reflectionColumn 1 k) := by
  obtain ⟨g1, g2, g3, g4⟩ := quotient_triangular
  fin_cases k
  · change q (τ 1 (monomial 0)) = combination bvec (reflectionColumn 1 0)
    rw [τ_artin 1 0 (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 1 0 = [(0, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 1)) = combination bvec (reflectionColumn 1 1)
    rw [τ_artin 1 1 (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 1 1 = [(1, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 2)) = combination bvec (reflectionColumn 1 2)
    rw [τ_artin 1 2 (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 1 2 = [(2, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 3)) = combination bvec (reflectionColumn 1 3)
    rw [τ_artin 1 3 (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 1 3 = [(3, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 4)) = combination bvec (reflectionColumn 1 4)
    rw [τ_artin 1 4 (z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat)) (-(1)) rfl (by
      change (z 1 - z 2) * (-(1)) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 1 4 = [(0, -1), (12, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + (-(1))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 5)) = combination bvec (reflectionColumn 1 5)
    rw [τ_artin 1 5 (z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat)) (-(z 3)) rfl (by
      change (z 1 - z 2) * (-(z 3)) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 1 5 = [(1, -1), (13, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + (-(z 3))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 6)) = combination bvec (reflectionColumn 1 6)
    rw [τ_artin 1 6 (z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat)) (-(z 3 ^ 2)) rfl (by
      change (z 1 - z 2) * (-(z 3 ^ 2)) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 1 6 = [(2, -1), (14, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + (-(z 3 ^ 2))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 7)) = combination bvec (reflectionColumn 1 7)
    rw [τ_artin 1 7 (z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat)) (-(z 3 ^ 3)) rfl (by
      change (z 1 - z 2) * (-(z 3 ^ 3)) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 1 7 = [(3, -1), (15, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + (-(z 3 ^ 3))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 8)) = combination bvec (reflectionColumn 1 8)
    rw [τ_artin 1 8 (z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (0 : Nat)) (-(z 1) - z 2) rfl (by
      change (z 1 - z 2) * (-(z 1) - z 2) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 1 8 = [(2, -1), (4, -1), (5, -1), (8, -1), (12, -1), (13, -1), (16, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + (-(z 1) - z 2)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))))))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (1) * g2
  · change q (τ 1 (monomial 9)) = combination bvec (reflectionColumn 1 9)
    rw [τ_artin 1 9 (z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (1 : Nat)) (-(z 1 * z 3) - z 2 * z 3) rfl (by
      change (z 1 - z 2) * (-(z 1 * z 3) - z 2 * z 3) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 1 9 = [(3, -1), (5, -1), (6, -1), (9, -1), (13, -1), (14, -1), (17, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + (-(z 1 * z 3) - z 2 * z 3)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))))))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3) * g2
  · change q (τ 1 (monomial 10)) = combination bvec (reflectionColumn 1 10)
    rw [τ_artin 1 10 (z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (2 : Nat)) (-(z 1 * z 3 ^ 2) - z 2 * z 3 ^ 2) rfl (by
      change (z 1 - z 2) * (-(z 1 * z 3 ^ 2) - z 2 * z 3 ^ 2) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 1 10 = [(6, -1), (7, -1), (10, -1), (14, -1), (15, -1), (18, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + (-(z 1 * z 3 ^ 2) - z 2 * z 3 ^ 2)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)))))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 2) * g2 + (-(1)) * g4
  · change q (τ 1 (monomial 11)) = combination bvec (reflectionColumn 1 11)
    rw [τ_artin 1 11 (z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (3 : Nat)) (-(z 1 * z 3 ^ 3) - z 2 * z 3 ^ 3) rfl (by
      change (z 1 - z 2) * (-(z 1 * z 3 ^ 3) - z 2 * z 3 ^ 3) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 1 11 = [(7, -1), (11, -1), (15, -1), (19, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + (-(z 1 * z 3 ^ 3) - z 2 * z 3 ^ 3)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 3) * g2 + (-(u 1) - u 2 - u 3) * g4
  · change q (τ 1 (monomial 12)) = combination bvec (reflectionColumn 1 12)
    rw [τ_artin 1 12 (z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat)) (1) rfl (by
      change (z 1 - z 2) * (1) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 1 12 = [(0, 1), (4, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + (1)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 13)) = combination bvec (reflectionColumn 1 13)
    rw [τ_artin 1 13 (z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat)) (z 3) rfl (by
      change (z 1 - z 2) * (z 3) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 1 13 = [(1, 1), (5, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + (z 3)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 14)) = combination bvec (reflectionColumn 1 14)
    rw [τ_artin 1 14 (z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat)) (z 3 ^ 2) rfl (by
      change (z 1 - z 2) * (z 3 ^ 2) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 1 14 = [(2, 1), (6, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + (z 3 ^ 2)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 15)) = combination bvec (reflectionColumn 1 15)
    rw [τ_artin 1 15 (z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat)) (z 3 ^ 3) rfl (by
      change (z 1 - z 2) * (z 3 ^ 3) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 1 15 = [(3, 1), (7, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + (z 3 ^ 3)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 16)) = combination bvec (reflectionColumn 1 16)
    rw [τ_artin 1 16 (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 1 16 = [(16, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 17)) = combination bvec (reflectionColumn 1 17)
    rw [τ_artin 1 17 (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 1 17 = [(17, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 18)) = combination bvec (reflectionColumn 1 18)
    rw [τ_artin 1 18 (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 1 18 = [(18, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 19)) = combination bvec (reflectionColumn 1 19)
    rw [τ_artin 1 19 (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 1 19 = [(19, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 20)) = combination bvec (reflectionColumn 1 20)
    rw [τ_artin 1 20 (z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (0 : Nat)) (-(z 1 * z 2)) rfl (by
      change (z 1 - z 2) * (-(z 1 * z 2)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 1 20 = [(3, 1), (16, -1), (17, -1), (20, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + (-(z 1 * z 2))) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2) * g2 + (-(1)) * g3
  · change q (τ 1 (monomial 21)) = combination bvec (reflectionColumn 1 21)
    rw [τ_artin 1 21 (z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (1 : Nat)) (-(z 1 * z 2 * z 3)) rfl (by
      change (z 1 - z 2) * (-(z 1 * z 2 * z 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 1 21 = [(17, -1), (18, -1), (21, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + (-(z 1 * z 2 * z 3))) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3) * g2 + (-(u 3)) * g3 + (1) * g4
  · change q (τ 1 (monomial 22)) = combination bvec (reflectionColumn 1 22)
    rw [τ_artin 1 22 (z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (2 : Nat)) (-(z 1 * z 2 * z 3 ^ 2)) rfl (by
      change (z 1 - z 2) * (-(z 1 * z 2 * z 3 ^ 2)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 1 22 = [(18, -1), (19, -1), (22, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + (-(z 1 * z 2 * z 3 ^ 2))) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3 ^ 2) * g2 + (-(u 3 ^ 2)) * g3 + (u 3) * g4
  · change q (τ 1 (monomial 23)) = combination bvec (reflectionColumn 1 23)
    rw [τ_artin 1 23 (z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (3 : Nat)) (-(z 1 * z 2 * z 3 ^ 3)) rfl (by
      change (z 1 - z 2) * (-(z 1 * z 2 * z 3 ^ 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 1 23 = [(19, -1), (23, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + (-(z 1 * z 2 * z 3 ^ 3))) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 2 * u 3 ^ 3) * g2 + (-(u 3 ^ 3)) * g3 + (-(u 1 * u 2) + u 3 ^ 2) * g4

set_option maxHeartbeats 2000000 in
set_option linter.unusedSimpArgs false in
private theorem reflection_column_2 (k : Fin 24) :
    q (τ 2 (monomial k)) = combination bvec (reflectionColumn 2 k) := by
  obtain ⟨g1, g2, g3, g4⟩ := quotient_triangular
  fin_cases k
  · change q (τ 2 (monomial 0)) = combination bvec (reflectionColumn 2 0)
    rw [τ_artin 2 0 (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (0 : Nat)) (0) rfl (by
      change (z 2 - z 3) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 2 0 = [(0, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 1)) = combination bvec (reflectionColumn 2 1)
    rw [τ_artin 2 1 (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (1 : Nat)) (-(1)) rfl (by
      change (z 2 - z 3) * (-(1)) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 2 1 = [(0, -1), (4, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (1 : Nat)) + (-(1))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 2)) = combination bvec (reflectionColumn 2 2)
    rw [τ_artin 2 2 (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (2 : Nat)) (-(z 2) - z 3) rfl (by
      change (z 2 - z 3) * (-(z 2) - z 3) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 2 2 = [(1, -1), (4, -1), (8, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (2 : Nat)) + (-(z 2) - z 3)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 3)) = combination bvec (reflectionColumn 2 3)
    rw [τ_artin 2 3 (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (3 : Nat)) (-(z 2 ^ 2) - z 2 * z 3 - z 3 ^ 2) rfl (by
      change (z 2 - z 3) * (-(z 2 ^ 2) - z 2 * z 3 - z 3 ^ 2) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 2 3 = [(2, -1), (3, -1), (5, -1), (6, -1), (8, -1), (9, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (3 : Nat)) + (-(z 2 ^ 2) - z 2 * z 3 - z 3 ^ 2)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)))))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (1) * g3
  · change q (τ 2 (monomial 4)) = combination bvec (reflectionColumn 2 4)
    rw [τ_artin 2 4 (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (0 : Nat)) (1) rfl (by
      change (z 2 - z 3) * (1) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 2 4 = [(0, 1), (1, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (0 : Nat)) + (1)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 5)) = combination bvec (reflectionColumn 2 5)
    rw [τ_artin 2 5 (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (1 : Nat)) (0) rfl (by
      change (z 2 - z 3) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 2 5 = [(5, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 6)) = combination bvec (reflectionColumn 2 6)
    rw [τ_artin 2 6 (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (2 : Nat)) (-(z 2 * z 3)) rfl (by
      change (z 2 - z 3) * (-(z 2 * z 3)) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 2 6 = [(5, -1), (9, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (2 : Nat)) + (-(z 2 * z 3))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 7)) = combination bvec (reflectionColumn 2 7)
    rw [τ_artin 2 7 (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (3 : Nat)) (-(z 2 ^ 2 * z 3) - z 2 * z 3 ^ 2) rfl (by
      change (z 2 - z 3) * (-(z 2 ^ 2 * z 3) - z 2 * z 3 ^ 2) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 2 7 = [(6, -1), (7, -1), (9, -1), (10, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (3 : Nat)) + (-(z 2 ^ 2 * z 3) - z 2 * z 3 ^ 2)) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3) * g3 + (-(1)) * g4
  · change q (τ 2 (monomial 8)) = combination bvec (reflectionColumn 2 8)
    rw [τ_artin 2 8 (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (0 : Nat)) (z 2 + z 3) rfl (by
      change (z 2 - z 3) * (z 2 + z 3) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 2 8 = [(1, 1), (2, 1), (4, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (0 : Nat)) + (z 2 + z 3)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 9)) = combination bvec (reflectionColumn 2 9)
    rw [τ_artin 2 9 (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (1 : Nat)) (z 2 * z 3) rfl (by
      change (z 2 - z 3) * (z 2 * z 3) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 2 9 = [(5, 1), (6, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (1 : Nat)) + (z 2 * z 3)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 10)) = combination bvec (reflectionColumn 2 10)
    rw [τ_artin 2 10 (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (2 : Nat)) (0) rfl (by
      change (z 2 - z 3) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 2 10 = [(10, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 11)) = combination bvec (reflectionColumn 2 11)
    rw [τ_artin 2 11 (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (3 : Nat)) (-(z 2 ^ 2 * z 3 ^ 2)) rfl (by
      change (z 2 - z 3) * (-(z 2 ^ 2 * z 3 ^ 2)) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) - (z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 2 11 = [(10, -1), (11, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (3 : Nat)) + (-(z 2 ^ 2 * z 3 ^ 2))) = (-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 3 ^ 2) * g3 + (-(u 2) - u 3) * g4
  · change q (τ 2 (monomial 12)) = combination bvec (reflectionColumn 2 12)
    rw [τ_artin 2 12 (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (0 : Nat)) (0) rfl (by
      change (z 2 - z 3) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 2 12 = [(12, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (0 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 13)) = combination bvec (reflectionColumn 2 13)
    rw [τ_artin 2 13 (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (1 : Nat)) (-(z 1)) rfl (by
      change (z 2 - z 3) * (-(z 1)) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 2 13 = [(12, -1), (16, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (1 : Nat)) + (-(z 1))) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 14)) = combination bvec (reflectionColumn 2 14)
    rw [τ_artin 2 14 (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (2 : Nat)) (-(z 1 * z 2) - z 1 * z 3) rfl (by
      change (z 2 - z 3) * (-(z 1 * z 2) - z 1 * z 3) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 2 14 = [(13, -1), (16, -1), (20, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (2 : Nat)) + (-(z 1 * z 2) - z 1 * z 3)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 15)) = combination bvec (reflectionColumn 2 15)
    rw [τ_artin 2 15 (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (3 : Nat)) (-(z 1 * z 2 ^ 2) - z 1 * z 2 * z 3 - z 1 * z 3 ^ 2) rfl (by
      change (z 2 - z 3) * (-(z 1 * z 2 ^ 2) - z 1 * z 2 * z 3 - z 1 * z 3 ^ 2) = (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 2 15 = [(14, -1), (15, -1), (17, -1), (18, -1), (20, -1), (21, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (3 : Nat)) + (-(z 1 * z 2 ^ 2) - z 1 * z 2 * z 3 - z 1 * z 3 ^ 2)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)))))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1) * g3
  · change q (τ 2 (monomial 16)) = combination bvec (reflectionColumn 2 16)
    rw [τ_artin 2 16 (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (0 : Nat)) (z 1) rfl (by
      change (z 2 - z 3) * (z 1) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 2 16 = [(12, 1), (13, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (0 : Nat)) + (z 1)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 17)) = combination bvec (reflectionColumn 2 17)
    rw [τ_artin 2 17 (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (1 : Nat)) (0) rfl (by
      change (z 2 - z 3) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 2 17 = [(17, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (1 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 18)) = combination bvec (reflectionColumn 2 18)
    rw [τ_artin 2 18 (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (2 : Nat)) (-(z 1 * z 2 * z 3)) rfl (by
      change (z 2 - z 3) * (-(z 1 * z 2 * z 3)) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 2 18 = [(17, -1), (21, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (2 : Nat)) + (-(z 1 * z 2 * z 3))) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 19)) = combination bvec (reflectionColumn 2 19)
    rw [τ_artin 2 19 (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (3 : Nat)) (-(z 1 * z 2 ^ 2 * z 3) - z 1 * z 2 * z 3 ^ 2) rfl (by
      change (z 2 - z 3) * (-(z 1 * z 2 ^ 2 * z 3) - z 1 * z 2 * z 3 ^ 2) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 2 19 = [(18, -1), (19, -1), (21, -1), (22, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (3 : Nat)) + (-(z 1 * z 2 ^ 2 * z 3) - z 1 * z 2 * z 3 ^ 2)) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 3) * g3 + (-(u 1)) * g4
  · change q (τ 2 (monomial 20)) = combination bvec (reflectionColumn 2 20)
    rw [τ_artin 2 20 (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (0 : Nat)) (z 1 * z 2 + z 1 * z 3) rfl (by
      change (z 2 - z 3) * (z 1 * z 2 + z 1 * z 3) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 2 20 = [(13, 1), (14, 1), (16, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (0 : Nat)) + (z 1 * z 2 + z 1 * z 3)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 21)) = combination bvec (reflectionColumn 2 21)
    rw [τ_artin 2 21 (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (1 : Nat)) (z 1 * z 2 * z 3) rfl (by
      change (z 2 - z 3) * (z 1 * z 2 * z 3) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 2 21 = [(17, 1), (18, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (1 : Nat)) + (z 1 * z 2 * z 3)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + ((1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 22)) = combination bvec (reflectionColumn 2 22)
    rw [τ_artin 2 22 (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (2 : Nat)) (0) rfl (by
      change (z 2 - z 3) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 2 22 = [(22, 1)] from rfl]
    simp only [combination, add_zero]
    change q (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (2 : Nat)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 2 (monomial 23)) = combination bvec (reflectionColumn 2 23)
    rw [τ_artin 2 23 (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (3 : Nat)) (-(z 1 * z 2 ^ 2 * z 3 ^ 2)) rfl (by
      change (z 2 - z 3) * (-(z 1 * z 2 ^ 2 * z 3 ^ 2)) = (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) - (z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 2 23 = [(22, -1), (23, -1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (3 : Nat)) + (-(z 1 * z 2 ^ 2 * z 3 ^ 2))) = (-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + ((-1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    linear_combination (u 1 * u 3 ^ 2) * g3 + (-(u 1 * u 2) - u 1 * u 3) * g4

theorem reflection_column (i : Fin 3) (k : Fin 24) :
    q (τ i (monomial k)) = combination bvec (reflectionColumn i k) := by
  fin_cases i
  · exact reflection_column_0 k
  · exact reflection_column_1 k
  · exact reflection_column_2 k



abbrev ColumnMatrix := Fin 24 → Column

private def colScale (c : ℤ) (xs : Column) : Column :=
  xs.map fun (k, d) => (k, c * d)

private theorem combination_append {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (xs ys : Column) :
    combination v (xs ++ ys) = combination v xs + combination v ys := by
  induction xs with
  | nil => simp [combination]
  | cons p xs ih =>
    rcases p with ⟨k, c⟩
    simp [combination, ih, add_assoc]

private theorem combination_scale {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (c : ℤ) (xs : Column) :
    combination v (colScale c xs) = c • combination v xs := by
  induction xs with
  | nil => simp [colScale, combination]
  | cons p xs ih =>
    rcases p with ⟨k, d⟩
    simp [colScale, combination, mul_smul, smul_add, ← ih]

private def cmul (A B : ColumnMatrix) : ColumnMatrix := fun j =>
  (B j).flatMap fun (k, c) => colScale c (A k)

private theorem combination_mul {M : Type*} [AddCommGroup M]
    (v : Fin 24 → M) (A : ColumnMatrix) (xs : Column) :
    combination v (xs.flatMap fun (k, c) => colScale c (A k)) =
      combination (fun k => combination v (A k)) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨k, c⟩
    simp only [List.flatMap_cons, combination_append, combination_scale, ih, combination]

private def cadd (A B : ColumnMatrix) : ColumnMatrix := fun j => A j ++ B j
private def cneg (A : ColumnMatrix) : ColumnMatrix := fun j => colScale (-1) (A j)
private def cone : ColumnMatrix := fun j => [(j, 1)]
private def czero : ColumnMatrix := fun _ => []

private def cpow (A : ColumnMatrix) : Nat → ColumnMatrix
  | 0 => cone
  | n + 1 => cmul (cpow A n) A

def matrix (A : ColumnMatrix) : Matrix (Fin 24) (Fin 24) ℤ :=
  fun i j => coefficients (A j) i

private theorem matrix_mul (A B : ColumnMatrix) : matrix (cmul A B) = matrix A * matrix B := by
  ext i j
  change combination (fun l => if i = l then 1 else 0)
    ((B j).flatMap fun (l, c) => colScale c (A l)) = _
  rw [Matrix.mul_apply, combination_mul, combination_eq_sum]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem matrix_add (A B : ColumnMatrix) : matrix (cadd A B) = matrix A + matrix B := by
  ext i j
  exact combination_append _ _ _

private theorem matrix_neg (A : ColumnMatrix) : matrix (cneg A) = -matrix A := by
  ext i j
  change combination _ (colScale (-1) (A j)) = -combination _ (A j)
  rw [combination_scale, neg_one_zsmul]

private theorem matrix_one : matrix cone = 1 := by
  ext i j
  simp [matrix, cone, coefficients, combination, Matrix.one_apply]

private theorem matrix_zero : matrix czero = 0 := rfl

private theorem matrix_pow (A : ColumnMatrix) (n : Nat) : matrix (cpow A n) = matrix A ^ n := by
  induction n with
  | zero => simp [cpow, matrix_one]
  | succ n ih => rw [cpow, matrix_mul, ih, pow_succ]

abbrev dotMatrix (i : Fin 4) : Matrix (Fin 24) (Fin 24) ℤ := matrix (dotColumn i)
abbrev reflectionMatrix (i : Fin 3) : Matrix (Fin 24) (Fin 24) ℤ := matrix (reflectionColumn i)

private theorem eq_matrix_of_check {A B : ColumnMatrix}
    (h : ∀ i j, coefficients (A j) i = coefficients (B j) i) : matrix A = matrix B :=
  funext fun i => funext (h i)

private theorem dot_commute_check (i j : Fin 4) :
    dotMatrix i * dotMatrix j = dotMatrix j * dotMatrix i := by
  simp only [← matrix_mul]
  apply eq_matrix_of_check
  fin_cases i <;> fin_cases j <;> decide +kernel


private def elementaryColumns (j : Fin 4) : ColumnMatrix :=
  match j.val with
  | 0 => (cadd (cadd (cadd (dotColumn 0) (dotColumn 1)) (dotColumn 2)) (dotColumn 3))
  | 1 => (cadd (cadd (cadd (cadd (cadd (cmul (dotColumn 0) (dotColumn 1)) (cmul (dotColumn 0) (dotColumn 2))) (cmul (dotColumn 0) (dotColumn 3))) (cmul (dotColumn 1) (dotColumn 2))) (cmul (dotColumn 1) (dotColumn 3))) (cmul (dotColumn 2) (dotColumn 3)))
  | 2 => (cadd (cadd (cadd (cmul (cmul (dotColumn 0) (dotColumn 1)) (dotColumn 2)) (cmul (cmul (dotColumn 0) (dotColumn 1)) (dotColumn 3))) (cmul (cmul (dotColumn 0) (dotColumn 2)) (dotColumn 3))) (cmul (cmul (dotColumn 1) (dotColumn 2)) (dotColumn 3)))
  | 3 => (cmul (cmul (cmul (dotColumn 0) (dotColumn 1)) (dotColumn 2)) (dotColumn 3))
  | _ => czero

private theorem elementary_check (j : Fin 4) : matrix (elementaryColumns j) = 0 := by
  rw [← matrix_zero]
  apply eq_matrix_of_check
  fin_cases j <;> decide +kernel

abbrev complexMatrix (A : Matrix (Fin 24) (Fin 24) ℤ) : Matrix (Fin 24) (Fin 24) Complex :=
  (Int.castRingHom Complex).mapMatrix A

private theorem dot_complex_commute (i j : Fin 4) :
    Commute (complexMatrix (dotMatrix i)) (complexMatrix (dotMatrix j)) := by
  change complexMatrix (dotMatrix i) * complexMatrix (dotMatrix j) =
    complexMatrix (dotMatrix j) * complexMatrix (dotMatrix i)
  simpa only [map_mul] using congrArg complexMatrix (dot_commute_check i j)

private abbrev dotAlgebra :=
  Algebra.adjoin Complex (Set.range (fun i => complexMatrix (dotMatrix i)))

open scoped IsMulCommutative in
private def evaluate : P →ₐ[Complex] Matrix (Fin 24) (Fin 24) Complex := by
  letI : IsMulCommutative dotAlgebra := Algebra.isMulCommutative_adjoin Complex
    (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
      exact dot_complex_commute i j)
  exact dotAlgebra.val.comp (MvPolynomial.aeval
    (fun i : Fin 4 => (⟨complexMatrix (dotMatrix i),
      Algebra.subset_adjoin (Set.mem_range_self i)⟩ : dotAlgebra)))

private theorem evaluate_X (i : Fin 4) : evaluate (z i) = complexMatrix (dotMatrix i) := by
  simp [evaluate]

private theorem evaluate_elementary (i : Fin 4) : evaluate (elementary i) = 0 := by
  rw [esymm_expanded]
  fin_cases i
  · change evaluate (z 0 + z 1 + z 2 + z 3) = 0
    have h := congrArg complexMatrix (elementary_check 0)
    change complexMatrix (matrix ((cadd (cadd (cadd (dotColumn 0) (dotColumn 1)) (dotColumn 2)) (dotColumn 3)))) = complexMatrix 0 at h
    simp only [map_add, evaluate_X]
    simpa only [matrix_add, matrix_mul, map_add, map_mul, map_zero] using h
  · change evaluate (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3) = 0
    have h := congrArg complexMatrix (elementary_check 1)
    change complexMatrix (matrix ((cadd (cadd (cadd (cadd (cadd (cmul (dotColumn 0) (dotColumn 1)) (cmul (dotColumn 0) (dotColumn 2))) (cmul (dotColumn 0) (dotColumn 3))) (cmul (dotColumn 1) (dotColumn 2))) (cmul (dotColumn 1) (dotColumn 3))) (cmul (dotColumn 2) (dotColumn 3))))) = complexMatrix 0 at h
    simp only [map_add, map_mul, evaluate_X]
    simpa only [matrix_add, matrix_mul, map_add, map_mul, map_zero] using h
  · change evaluate (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3) = 0
    have h := congrArg complexMatrix (elementary_check 2)
    change complexMatrix (matrix ((cadd (cadd (cadd (cmul (cmul (dotColumn 0) (dotColumn 1)) (dotColumn 2)) (cmul (cmul (dotColumn 0) (dotColumn 1)) (dotColumn 3))) (cmul (cmul (dotColumn 0) (dotColumn 2)) (dotColumn 3))) (cmul (cmul (dotColumn 1) (dotColumn 2)) (dotColumn 3))))) = complexMatrix 0 at h
    simp only [map_add, map_mul, evaluate_X]
    simpa only [matrix_add, matrix_mul, map_add, map_mul, map_zero] using h
  · change evaluate (z 0 * z 1 * z 2 * z 3) = 0
    have h := congrArg complexMatrix (elementary_check 3)
    change complexMatrix (matrix ((cmul (cmul (cmul (dotColumn 0) (dotColumn 1)) (dotColumn 2)) (dotColumn 3)))) = complexMatrix 0 at h
    simp only [map_mul, evaluate_X]
    simpa only [matrix_add, matrix_mul, map_add, map_mul, map_zero] using h
private def evaluateQuotient : V →ₐ[Complex] Matrix (Fin 24) (Fin 24) Complex :=
  Ideal.Quotient.liftₐ I evaluate (by
    have h : I ≤ RingHom.ker evaluate :=
      Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact evaluate_elementary j)
    exact fun _ hp => h hp)

private theorem evaluateQuotient_q (f : P) :
    evaluateQuotient (q f) = evaluate f := rfl

private def monomialColumns (k : Fin 24) : ColumnMatrix :=
  let (a, b, c) := exponents k
  cmul (cmul (cpow (dotColumn 1) a.val) (cpow (dotColumn 2) b.val))
    (cpow (dotColumn 3) c.val)

private theorem cyclic_check (k j : Fin 24) :
    matrix (monomialColumns k) j 0 = if j = k then 1 else 0 := by
  change coefficients (monomialColumns k 0) j = _
  revert k j
  decide +kernel

private theorem evaluate_monomial (k : Fin 24) :
    evaluate (monomial k) = complexMatrix (matrix (monomialColumns k)) := by
  simp only [artin, monomialColumns, map_mul, map_pow, evaluate_X, matrix_mul, matrix_pow]

/- In place of the Buchberger independence argument of Lemma 2, use the
   checked cyclic integral multiplication operators. The elementary
   symmetric generators vanish, so evaluation factors through the actual
   complex quotient. Its constant column sends each Artin monomial to a
   different coordinate vector. -/
private def constantColumn : V →ₗ[Complex] (Fin 24 → Complex) where
  toFun f j := evaluateQuotient f j 0
  map_add' f g := by ext j; rw [map_add]; rfl
  map_smul' c f := by
    ext j
    change evaluateQuotient (c • f) j 0 = c • (evaluateQuotient f j 0)
    rw [map_smul]
    rfl

private theorem constantColumn_basis (k j : Fin 24) :
    constantColumn (bvec k) j = if j = k then 1 else 0 := by
  change evaluateQuotient (q (monomial k)) j 0 = _
  rw [evaluateQuotient_q, evaluate_monomial]
  change ((matrix (monomialColumns k) j 0 : ℤ) : Complex) = _
  rw [cyclic_check]
  split <;> simp

private theorem independent : LinearIndependent Complex bvec := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  have h := congrArg (fun y : V => constantColumn y j) hg
  let l : V →ₗ[Complex] Complex := (LinearMap.proj j).comp constantColumn
  change l (∑ k, g k • bvec k) = l 0 at h
  rw [map_sum, map_zero] at h
  simpa [l, map_smul, constantColumn_basis, smul_eq_mul] using h


private theorem span_top : ⊤ ≤ Submodule.span Complex (Set.range bvec) := by
  let W := Submodule.span Complex (Set.range bvec)
  have bmem (k : Fin 24) : bvec k ∈ W :=
    Submodule.subset_span (Set.mem_range_self k)
  have combination_mem (xs : Column) : combination bvec xs ∈ W := by
    rw [combination_eq_sum]
    exact W.sum_mem fun k _ => by
      rw [← Int.cast_smul_eq_zsmul Complex]
      exact W.smul_mem _ (bmem k)
  have mul_mem (i : Fin 4) (v : V) (hv : v ∈ W) : u i * v ∈ W := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      rw [dot_column]
      exact combination_mem _
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact W.add_mem hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact W.smul_mem c hx
  have one_mem : (1 : V) ∈ W := by
    have h := bmem 0
    change q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) ∈ W at h
    simpa only [pow_zero, mul_one, map_one] using h
  have pol_mem (f : P) : q f ∈ W := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      change q ((algebraMap Complex P) c) ∈ W
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact W.smul_mem c one_mem
    | add f g hf hg =>
      rw [map_add]
      exact W.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul, mul_comm]
      exact mul_mem i (q f) hf
  intro v _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective Complex I v
  exact pol_mem f

def basis : Module.Basis (Fin 24) Complex V := Module.Basis.mk independent span_top

theorem basis_apply (i : Fin 24) : basis i = q (monomial i) :=
  Module.Basis.mk_apply independent span_top i

def quotientTau (i : Fin 3) : Module.End Complex V :=
  q.toLinearMap.liftOfSurjective (Ideal.Quotient.mkₐ_surjective Complex I)
    ⟨q.toLinearMap.comp (τ i), by
      intro f hf
      change q f = 0 at hf
      change q (τ i f) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (τ_stable i f (Ideal.Quotient.eq_zero_iff_mem.mp hf))⟩

theorem quotientTau_q (i : Fin 3) (f : P) : quotientTau i (q f) = q (τ i f) :=
  LinearMap.equivOfSurjective_apply _ _

private theorem toLin_column (A : ColumnMatrix) (k : Fin 24) :
    (Matrix.toLinAlgEquiv basis (complexMatrix (matrix A))) (basis k) =
      combination bvec (A k) := by
  rw [Matrix.toLinAlgEquiv_self, combination_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [basis_apply]
  change ((coefficients (A k) j : ℤ) : Complex) • bvec j =
    coefficients (A k) j • bvec j
  rw [Int.cast_smul_eq_zsmul]

theorem dot_action (i : Fin 4) :
    Matrix.toLinAlgEquiv basis (complexMatrix (dotMatrix i)) =
      LinearMap.mulLeft Complex (u i) := by
  apply basis.ext
  intro k
  rw [toLin_column]
  rw [basis_apply]
  exact (dot_column i k).symm

theorem reflection_action (i : Fin 3) :
    Matrix.toLinAlgEquiv basis (complexMatrix (reflectionMatrix i)) = quotientTau i := by
  apply basis.ext
  intro k
  rw [toLin_column, basis_apply, quotientTau_q]
  exact (reflection_column i k).symm


/- Lemma 2 proves the Coxeter relations in rational crossed-product form.
   Here the integral operator identities are checked on all 24 columns
   with the article's reduction (19) and divided differences (20). Sparse
   composition computes each check, and matrix_mul proves its meaning. -/
private theorem reflection_square_check (i : Fin 3) : reflectionMatrix i ^ 2 = 1 := by
  simp only [pow_two, ← matrix_mul, ← matrix_one]
  apply eq_matrix_of_check
  fin_cases i <;> decide +kernel

private theorem reflection_braid_check (i j : Fin 3) (h : j.val = i.val + 1) :
    reflectionMatrix i * reflectionMatrix j * reflectionMatrix i =
      reflectionMatrix j * reflectionMatrix i * reflectionMatrix j := by
  simp only [← matrix_mul]
  apply eq_matrix_of_check
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ (_ = _)) h) | decide +kernel

private theorem reflection_far_check (i j : Fin 3)
    (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    reflectionMatrix i * reflectionMatrix j = reflectionMatrix j * reflectionMatrix i := by
  simp only [← matrix_mul]
  apply eq_matrix_of_check
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ (_ ∨ _)) h) | decide +kernel

open DegenerateAffineHeckeAlgebra in
private theorem far_mixed_check (i : Fin 3) (j : Fin 4) (hlo : j ≠ lo i) (hhi : j ≠ hi i) :
    reflectionMatrix i * (-dotMatrix j) = (-dotMatrix j) * reflectionMatrix i := by
  simp only [← matrix_neg, ← matrix_mul]
  apply eq_matrix_of_check
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; exact hlo (by decide)) | (exfalso; exact hhi (by decide)) | decide +kernel

open DegenerateAffineHeckeAlgebra in
private theorem hi_mixed_check (i : Fin 3) :
    reflectionMatrix i * (-dotMatrix (hi i)) - (-dotMatrix (lo i)) * reflectionMatrix i = 1 := by
  simp only [sub_eq_add_neg, ← matrix_neg, ← matrix_mul, ← matrix_add, ← matrix_one]
  apply eq_matrix_of_check
  fin_cases i <;> decide +kernel

open DegenerateAffineHeckeAlgebra in
private theorem lo_mixed_check (i : Fin 3) :
    (-dotMatrix (hi i)) * reflectionMatrix i - reflectionMatrix i * (-dotMatrix (lo i)) = 1 := by
  simp only [sub_eq_add_neg, ← matrix_neg, ← matrix_mul, ← matrix_add, ← matrix_one]
  apply eq_matrix_of_check
  fin_cases i <;> decide +kernel


/- The registered supplier's size-four generators, relators and quotient
   projection are definitionally the ones in the reviewed endpoint. -/
open DegenerateAffineHeckeAlgebra

private def transfer : Matrix (Fin 24) (Fin 24) ℤ →+* Module.End Complex V :=
  (Matrix.toLinAlgEquiv basis).toRingHom.comp ((Int.castRingHom Complex).mapMatrix)

private def assign : Generators 4 → Module.End Complex V :=
  Sum.elim (fun j => transfer (-dotMatrix j)) (fun i => transfer (reflectionMatrix i))

private def freeModel : Free Complex 4 →ₐ[Complex] Module.End Complex V :=
  FreeAlgebra.lift Complex assign

private theorem freeModel_dot (j : Fin 4) :
    freeModel (freeDot Complex j) = transfer (-dotMatrix j) :=
  FreeAlgebra.lift_ι_apply assign (Sum.inl j)

private theorem freeModel_reflection (i : Fin 3) :
    freeModel (freeReflection Complex (d := 4) i) = transfer (reflectionMatrix i) :=
  FreeAlgebra.lift_ι_apply assign (Sum.inr i)

private theorem freeModel_relator (r : Free Complex 4) (h : r ∈ relators Complex 4) :
    freeModel r = 0 := by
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
  · simpa only [map_mul, map_sub, map_one] using congrArg transfer (hi_mixed_check i)
  · simpa only [map_mul, map_sub, map_one] using congrArg transfer (lo_mixed_check i)

private theorem freeModel_factors :
    (ideal Complex 4).ringCon ≤ RingCon.ker freeModel.toRingHom := by
  have h : ideal Complex 4 ≤ TwoSidedIdeal.ker freeModel.toRingHom :=
    TwoSidedIdeal.span_le.mpr (fun r hr =>
      (TwoSidedIdeal.mem_ker freeModel.toRingHom).mpr (freeModel_relator r hr))
  intro a b hab
  have hab' := h ((TwoSidedIdeal.rel_iff (ideal Complex 4) a b).mp hab)
  apply (RingCon.ker_apply _).mpr
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact (TwoSidedIdeal.mem_ker _).mp hab'

/- MO469530, “Some further observations”, passes from e_T f e_S = 0
   for symmetric f to vanishing on its whole polynomial ideal. Manuscript
   §4 refutes this using the nonzero leading coefficient
   (x₁ - 2x₂ + x₃)/18 for e_column x₁ e_hook and multiplication by the
   nonzero central x₁ + x₂ + x₃. Here the ideal is used only in an
   actual representation of the source algebra. -/
def representation : Quotient Complex 4 →ₐ[Complex] Module.End Complex V :=
  RingCon.liftₐ (ideal Complex 4).ringCon freeModel freeModel_factors

theorem representation_dot (j : Fin 4) :
    representation (dot Complex j) = -LinearMap.mulLeft Complex (u j) := by
  change freeModel (freeDot Complex j) = _
  rw [freeModel_dot, map_neg]
  exact congrArg Neg.neg (dot_action j)

theorem representation_reflection (i : Fin 3) :
    representation (reflection Complex (d := 4) i) = quotientTau i :=
  (freeModel_reflection i).trans (reflection_action i)

end CoinvariantModel

end


theorem CoinvariantModel : (
let P := MvPolynomial (Fin 4) Complex
let z : Fin 4 → P := MvPolynomial.X
let I : Ideal P :=
  Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.esymm (Fin 4) Complex (j.val + 1)))
let V := HasQuotient.Quotient P I
let q : AlgHom Complex P V := Ideal.Quotient.mkₐ Complex I
let exponents : Fin 24 ≃ (Fin 2 × Fin 3 × Fin 4) :=
  Equiv.trans (Equiv.symm (finProdFinEquiv : (Fin 2 × Fin 12) ≃ Fin 24))
    (Equiv.prodCongr (Equiv.refl (Fin 2))
      (Equiv.symm (finProdFinEquiv : (Fin 3 × Fin 4) ≃ Fin 12)))
let D := DegenerateAffineHeckeAlgebra.{0} 4
let H := RingCon.Quotient (TwoSidedIdeal.ringCon D.1)
let x : Fin 4 → H :=
  fun j => D.2.1 (FreeAlgebra.ι Complex (Sum.inl j : Sum (Fin 4) (Fin 3)))
let s : Fin 3 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
let σ : Fin 3 → AlgHom Complex P P :=
  fun i => MvPolynomial.rename (Equiv.swap (Fin.castSucc i) (Fin.succ i))
(∃ B : Module.Basis (Fin 24) Complex V, ∀ k : Fin 24,
  let (a, b, c) := exponents k
  B k = q (z 1 ^ a.val * z 2 ^ b.val * z 3 ^ c.val)) ∧
  ∃ (dd : Fin 3 → Module.End Complex P) (ρ : AlgHom Complex H (Module.End Complex V)),
    (∀ (i : Fin 3) (f : P),
      (z (Fin.castSucc i) - z (Fin.succ i)) * dd i f = f - σ i f) ∧
    (∀ j : Fin 4, ρ (x j) = -LinearMap.mulLeft Complex (q (z j))) ∧
    (∀ (i : Fin 3) (f : P), ρ (s i) (q f) = q (σ i f + dd i f))
) :=
(by
  exact ⟨⟨CoinvariantModel.basis, CoinvariantModel.basis_apply⟩,
    CoinvariantModel.divided, CoinvariantModel.representation,
    CoinvariantModel.divided_spec, CoinvariantModel.representation_dot,
    fun i f => by
      change CoinvariantModel.representation
        (DegenerateAffineHeckeAlgebra.reflection Complex (d := 4) i) (CoinvariantModel.q f) = _
      rw [CoinvariantModel.representation_reflection, CoinvariantModel.quotientTau_q]
      rfl⟩)

#print axioms CoinvariantModel
