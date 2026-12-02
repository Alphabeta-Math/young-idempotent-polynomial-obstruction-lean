import Fibers
import Division
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

namespace CentreCollapse
open scoped BigOperators
noncomputable section

section
variable {n : ℕ}
local instance : Algebra (Z n) (P n) := polynomialScalars n
local instance : Algebra (Z n) (H n) := heckeScalars n

def sandwich (eT eR : H n) : P n →ₗ[Z n] H n where
  toFun p := eT * dot n p * eR
  map_add' p q := by simp [mul_add, add_mul]
  map_smul' c p := by
    change eT * dot n (c.val * p) * eR = dot n c.val * (eT * dot n p * eR)
    rw [map_mul, ← mul_assoc eT, ← symmetricCentral n c eT]
    simp only [mul_assoc]

abbrev Indices (n : ℕ) := Artin n × W n
abbrev CentralCoord (b : Module.Basis (Indices n) (Z n) (H n)) := b.equivFun
abbrev Lead (n : ℕ) :=
  Division.Leads (I := Indices n) (MonomialOrder.degLex : MonomialOrder (Fin n))
abbrev CVector (n : ℕ) := Indices n → P n

theorem transport_sum {A : Type*} [Fintype A]
    (parameter : Z n ≃ₐ[Complex] P n) (col : A → Indices n → Z n)
    (c : A → Z n) :
    (fun i => parameter ((∑ a, c a • col a) i)) =
      ∑ a, parameter (c a) • (fun i => parameter (col a i)) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, map_mul]

/- The sandwich is linear over the symmetric coefficient ring. Its target
   can be any Hecke element, so the result applies to both reviewed
   projector formulas with the same proof. -/
theorem criterion (artin : Module.Basis (Artin n) (Z n) (P n))
    (b : Module.Basis (Indices n) (Z n) (H n))
    (parameter : Z n ≃ₐ[Complex] P n) (eT eR : H n) :
    let L := sandwich eT eR
    let centralCoord : H n → Indices n → Z n := CentralCoord b
    let coord : H n → CVector n := fun y i => parameter (centralCoord y i)
    let centralColumn : Artin n → Indices n → Z n := fun a => centralCoord (L (artin a))
    let centralSpan := Submodule.span (Z n) (Set.range centralColumn)
    let column : Artin n → CVector n := fun a => coord (L (artin a))
    let M := Submodule.span (P n) (Set.range column)
    ∃ (m : ℕ) (g : Fin m → CVector n) (lift : Fin m → Artin n → Z n),
      (∀ k, g k = ∑ a, parameter (lift k a) • column a) ∧
      (∀ v ∈ M, ∀ i a, Lead n v i a → ∃ k b, Lead n (g k) i b ∧ b ≤ a) ∧
      ∀ target : H n,
        let v := coord target
        let collapse := ∃ F : P n, target = L F
        (collapse ↔ centralCoord target ∈ centralSpan) ∧
        ∃ (q : Fin m → P n) (r : CVector n),
          v = (∑ k, q k • g k) + r ∧
          (∀ i a, (r i).coeff a ≠ 0 → ¬ ∃ k b, Lead n (g k) i b ∧ b ≤ a) ∧
          (r = 0 ↔ collapse) ∧
          (r = 0 →
            let c := fun a : Artin n => ∑ k : Fin m, parameter.symm (q k) * lift k a
            let F := ∑ a, c a • artin a
            target = L F) := by
  classical
  intro L centralCoord coord centralColumn centralSpan column M
  have hcoord : Function.Injective coord := by
    intro x y h
    apply (CentralCoord b).injective
    funext i
    exact parameter.injective (congrFun h i)
  have hlin (c : Artin n → Z n) :
      centralCoord (L (∑ a, c a • artin a)) = ∑ a, c a • centralColumn a := by
    change CentralCoord b (L (∑ a, c a • artin a)) = ∑ a, c a • centralColumn a
    simp only [_root_.map_sum, map_smul]
    rfl
  have hparam (c : Artin n → Z n) :
      coord (L (∑ a, c a • artin a)) = ∑ a, parameter (c a) • column a := by
    change (fun i => parameter (centralCoord (L (∑ a, c a • artin a)) i)) = _
    rw [hlin]
    exact transport_sum parameter centralColumn c
  have hcentral (target : H n) :
      (∃ F : P n, target = L F) ↔ centralCoord target ∈ centralSpan := by
    rw [show centralSpan = Submodule.span (Z n) (Set.range centralColumn) from rfl,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨F,rfl⟩
      exact ⟨fun a => artin.repr F a, by rw [← hlin, Module.Basis.sum_repr]⟩
    · rintro ⟨c,hc⟩
      exact ⟨∑ a, c a • artin a, (CentralCoord b).injective (hc.symm.trans (hlin c).symm)⟩
  have hmember (target : H n) :
      coord target ∈ M ↔ ∃ F : P n, target = L F := by
    rw [show M = Submodule.span (P n) (Set.range column) from rfl,
      Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c,hc⟩
      let d := fun a => parameter.symm (c a)
      refine ⟨∑ a, d a • artin a, hcoord (hc.symm.trans ?_)⟩
      rw [hparam]
      simp [d]
    · rintro ⟨F,rfl⟩
      refine ⟨fun a => parameter (artin.repr F a), ?_⟩
      rw [← hparam, Module.Basis.sum_repr]
  obtain ⟨m,g,hg,hcover⟩ := Division.finiteLeads MonomialOrder.degLex M
  have hc (k : Fin m) : ∃ (c : Artin n → P n), ∑ a, c a • column a = g k :=
    (Submodule.mem_span_range_iff_exists_fun (P n)).mp (hg k)
  let lift (k : Fin m) (a : Artin n) := parameter.symm ((hc k).choose a)
  have hlift (k : Fin m) : g k = ∑ a, parameter (lift k a) • column a := by
    simpa [lift] using ((hc k).choose_spec).symm
  refine ⟨m,g,lift,hlift,hcover,?_⟩
  intro target v collapse
  refine ⟨hcentral target, ?_⟩
  obtain ⟨q,r,hq,hr⟩ := Division.divide MonomialOrder.degLex g v
  have hcomb : (∑ k, q k • g k) ∈ M := Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (hg k)
  refine ⟨q,r,hq,hr,?_,?_⟩
  · change r = 0 ↔ ∃ F : P n, target = L F
    rw [← hmember]
    constructor
    · intro hz
      change v ∈ M
      rwa [hq, hz, add_zero]
    · intro hv
      change v ∈ M at hv
      have hm : r ∈ M := by
        rw [hq] at hv
        exact (Submodule.add_mem_iff_right _ hcomb).mp hv
      by_contra hn
      obtain ⟨i,a,ha⟩ := Division.exists_leads MonomialOrder.degLex hn
      exact hr i a ha.1 (hcover r hm i a ha)
  · intro hz c F
    apply hcoord
    change v = coord (L F)
    rw [hq, hz, add_zero, show F = ∑ a, c a • artin a from rfl, hparam]
    simp_rw [hlift, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    change (∑ k, (q k * parameter (lift k a)) • column a) =
      parameter (∑ k, parameter.symm (q k) * lift k a) • column a
    rw [← Finset.sum_smul, _root_.map_sum]
    simp

end
end
end CentreCollapse
