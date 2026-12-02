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
      (by rw [mul_comm]; exact I.mul_mem_left _ hf) (I.mul_mem_left _ h.2)⟩

private theorem τ_stable (i : Fin 3) (f : P) (hf : f ∈ I) : τ i f ∈ I :=
  I.add_mem (stable i f hf).1 (stable i f hf).2
#check LinearMap.liftOfSurjective
#check LinearMap.liftOfSurjective_apply
#check Submodule.liftQ
#check Submodule.liftQ_apply
#check Submodule.Quotient.eq_zero_iff_mem
#check LinearMap.ker_le_ker_comp
#check Ideal.Quotient.liftₐ_apply
#check Ideal.Quotient.liftₐ_mk
#check AlgHom.ker
#check RingHom.ker
#check RingCon.ker_rel
#check RingCon.ker_apply
#check LinearMap.smul_apply
#check Module.Basis.equivFun_symm_apply
#check Module.Basis.equivFun_self
#check Matrix.toLinAlgEquiv_apply
#check MvPolynomial.aeval_C
#check Finset.sum_list_map_count
#check Finset.univ_fin24
end CoinvariantModel
