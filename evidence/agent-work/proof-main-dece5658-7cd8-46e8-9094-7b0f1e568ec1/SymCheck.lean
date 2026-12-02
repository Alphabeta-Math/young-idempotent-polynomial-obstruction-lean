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
    simp only [map_add, map_mul, evaluate_X]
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
    simp only [map_add, map_mul, evaluate_X]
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
    simp only [RingHom.id_apply, AlgHom.map_smul]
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
end CoinvariantModel
