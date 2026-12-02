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
      Finset.prod_insert, Finset.prod_singleton]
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
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton,
      Finset.prod_insert, Finset.prod_singleton]
    ring

private theorem q_elementary (i : Fin 4) : q (elementary i) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))

private theorem triangular {A : Type*} [CommRing A]
    (x0 x1 x2 x3 : A)
    (e1 : x0 + x1 + x2 + x3 = 0)
    (e2 : x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3 = 0)
    (e3 : x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3 = 0)
    (e4 : x0 * x1 * x2 * x3 = 0)
    : (x0 + x1 + x2 + x3 = 0) ∧
      (x1 ^ 2 + x1 * x2 + x1 * x3 + x2 ^ 2 + x2 * x3 + x3 ^ 2 = 0) ∧
      (x2 ^ 3 + x2 ^ 2 * x3 + x2 * x3 ^ 2 + x3 ^ 3 = 0) ∧
      (x3 ^ 4 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (1) * e1
  · linear_combination (x1 + x2 + x3) * e1 - (1) * e2
  · linear_combination (x2 ^ 2 + x2 * x3 + x3 ^ 2) * e1 - (x2 + x3) * e2 + (1) * e3
  · linear_combination (x3 ^ 3) * e1 - (x3 ^ 2) * e2 + (x3) * e3 - (1) * e4

abbrev u (j : Fin 4) : V := q (z j)

private theorem quotient_triangular :
    (u 0 + u 1 + u 2 + u 3 = 0) ∧
    (u 1 ^ 2 + u 1 * u 2 + u 1 * u 3 + u 2 ^ 2 + u 2 * u 3 + u 3 ^ 2 = 0) ∧
    (u 2 ^ 3 + u 2 ^ 2 * u 3 + u 2 * u 3 ^ 2 + u 3 ^ 3 = 0) ∧
    (u 3 ^ 4 = 0) := by
  apply triangular (u 0) (u 1) (u 2) (u 3)
  · have h := q_elementary 0
    rw [esymm_expanded] at h
    change q (z 0 + z 1 + z 2 + z 3) = 0 at h
    simpa only [map_add, map_mul] using h
  · have h := q_elementary 1
    rw [esymm_expanded] at h
    change q (z 0 * z 1 + z 0 * z 2 + z 0 * z 3 + z 1 * z 2 + z 1 * z 3 + z 2 * z 3) = 0 at h
    simpa only [map_add, map_mul] using h
  · have h := q_elementary 2
    rw [esymm_expanded] at h
    change q (z 0 * z 1 * z 2 + z 0 * z 1 * z 3 + z 0 * z 2 * z 3 + z 1 * z 2 * z 3) = 0 at h
    simpa only [map_add, map_mul] using h
  · have h := q_elementary 3
    rw [esymm_expanded] at h
    change q (z 0 * z 1 * z 2 * z 3) = 0 at h
    simpa only [map_add, map_mul] using h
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
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 1)) = combination bvec (reflectionColumn 0 1)
    rw [τ_artin 0 1 (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 1 = [(1, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 2)) = combination bvec (reflectionColumn 0 2)
    rw [τ_artin 0 2 (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 2 = [(2, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 3)) = combination bvec (reflectionColumn 0 3)
    rw [τ_artin 0 3 (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 3 = [(3, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 4)) = combination bvec (reflectionColumn 0 4)
    rw [τ_artin 0 4 (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 0 4 = [(4, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 5)) = combination bvec (reflectionColumn 0 5)
    rw [τ_artin 0 5 (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 5 = [(5, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 6)) = combination bvec (reflectionColumn 0 6)
    rw [τ_artin 0 6 (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 6 = [(6, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 7)) = combination bvec (reflectionColumn 0 7)
    rw [τ_artin 0 7 (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 7 = [(7, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 8)) = combination bvec (reflectionColumn 0 8)
    rw [τ_artin 0 8 (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))
      ring)]
    rw [show reflectionColumn 0 8 = [(8, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 9)) = combination bvec (reflectionColumn 0 9)
    rw [τ_artin 0 9 (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 0 9 = [(9, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 10)) = combination bvec (reflectionColumn 0 10)
    rw [τ_artin 0 10 (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 0 10 = [(10, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 0 (monomial 11)) = combination bvec (reflectionColumn 0 11)
    rw [τ_artin 0 11 (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 0 - z 1) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) - (z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 0 11 = [(11, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 0 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (3 : Nat))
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
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 1)) = combination bvec (reflectionColumn 1 1)
    rw [τ_artin 1 1 (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 1 1 = [(1, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 2)) = combination bvec (reflectionColumn 1 2)
    rw [τ_artin 1 2 (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 1 2 = [(2, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 3)) = combination bvec (reflectionColumn 1 3)
    rw [τ_artin 1 3 (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat)) - (z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 1 3 = [(3, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (0 : Nat) * z 1 ^ (0 : Nat) * z 3 ^ (3 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (3 : Nat))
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
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (0 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 17)) = combination bvec (reflectionColumn 1 17)
    rw [τ_artin 1 17 (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat))
      ring)]
    rw [show reflectionColumn 1 17 = [(17, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 18)) = combination bvec (reflectionColumn 1 18)
    rw [τ_artin 1 18 (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat))
      ring)]
    rw [show reflectionColumn 1 18 = [(18, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (2 : Nat))
    simp only [map_mul, map_pow, map_add, map_neg, map_sub, map_natCast, map_one, map_zero, zsmul_eq_mul]
    ring
  · change q (τ 1 (monomial 19)) = combination bvec (reflectionColumn 1 19)
    rw [τ_artin 1 19 (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat)) (0) rfl (by
      change (z 1 - z 2) * (0) = (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat)) - (z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat))
      ring)]
    rw [show reflectionColumn 1 19 = [(19, 1)] from rfl]
    simp only [combination, add_zero]
    change q ((z 2 ^ (1 : Nat) * z 1 ^ (1 : Nat) * z 3 ^ (3 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (3 : Nat))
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
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (0 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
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
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (1 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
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
    change q ((z 1 ^ (0 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (2 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (0 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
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
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (0 : Nat) * z 2 ^ (0 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (0 : Nat) * z 3 ^ (0 : Nat))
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
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (1 : Nat) * z 2 ^ (1 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (1 : Nat) * z 3 ^ (1 : Nat))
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
    change q ((z 1 ^ (1 : Nat) * z 3 ^ (2 : Nat) * z 2 ^ (2 : Nat)) + (0)) = (1 : ℤ) • q (z 1 ^ (1 : Nat) * z 2 ^ (2 : Nat) * z 3 ^ (2 : Nat))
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

end CoinvariantModel
