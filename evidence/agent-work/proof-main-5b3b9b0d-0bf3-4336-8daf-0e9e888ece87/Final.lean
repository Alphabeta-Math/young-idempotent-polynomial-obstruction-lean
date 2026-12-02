import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.Prod.Lex.Basic
import Proofs.DegenerateAffineHeckePBW

set_option maxHeartbeats 2000000

namespace CentreCollapse
open scoped BigOperators
open DegenerateAffineHeckeAlgebra
noncomputable section

abbrev P (n : ℕ) := MvPolynomial (Fin n) Complex
abbrev H (n : ℕ) := Quotient Complex n
abbrev W (n : ℕ) := Equiv.Perm (Fin n)
abbrev Z (n : ℕ) := ↥(MvPolynomial.symmetricSubalgebra (Fin n) Complex)
abbrev Artin (n : ℕ) := (i : Fin n) → Fin (i.val + 1)
abbrev dot (n : ℕ) := polynomial Complex n
abbrev perm (n : ℕ) := permutation Complex n

abbrev polynomialScalars (n : ℕ) : Algebra (Z n) (P n) :=
  RingHom.toAlgebra (Subalgebra.val (MvPolynomial.symmetricSubalgebra _ _)).toRingHom

/- The registered HeckePBW.basis gives polynomial fibers in the permutation
   index. The registered HeckePBW.modelCombination_injective and
   HeckePBW.model_polynomial make the crossed-product model faithful on
   those fibers. The group and polynomial maps come from the compiled
   presentation and agree with the Complex specialization. -/
def fiberIndex (n : ℕ) : ((Fin n → ℕ) × W n) ≃ (Σ _ : W n, Fin n →₀ ℕ) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (Equiv.refl _) Finsupp.equivFunOnFinite.symm).trans
      (Equiv.sigmaEquivProd _ _).symm)

def fibers (n : ℕ) : H n ≃ₗ[Complex] (W n → P n) :=
  (HeckePBW.basis Complex n).equiv (Pi.basis fun _ : W n =>
    MvPolynomial.basisMonomials (Fin n) Complex) (fiberIndex n)

theorem fibers_basis (n : ℕ) (a : Fin n → ℕ) (w : W n) :
    fibers n (HeckePBW.basis Complex n (a, w)) = Pi.single w (HeckePBW.mono Complex n a) := by
  classical
  rw [fibers, Module.Basis.equiv_apply, Pi.basis_apply, HeckePBW.mono_eq]
  rfl

def fiberTerm (n : ℕ) (w : W n) : (W n → P n) →ₗ[Complex] H n where
  toFun f := dot n (f w) * perm n w
  map_add' f g := by change dot n (f w + g w) * _ = _
                     rw [map_add, add_mul]
  map_smul' c f := by
    change dot n (c • f w) * _ = c • (_ * _)
    rw [map_smul, Algebra.smul_mul_assoc]

def fiberSum (n : ℕ) : (W n → P n) →ₗ[Complex] H n :=
  ∑ w, fiberTerm n w

theorem fiberSum_apply (n : ℕ) (f : W n → P n) :
    fiberSum n f = ∑ w, dot n (f w) * perm n w := by
  rw [fiberSum, LinearMap.sum_apply]
  rfl

theorem fiberSum_single (n : ℕ) (w : W n) (f : P n) :
    fiberSum n (Pi.single w f) = dot n f * perm n w := by
  classical
  rw [fiberSum_apply, Finset.sum_eq_single w, Pi.single_eq_same]
  · intro u _ h
    rw [Pi.single_eq_of_ne h, map_zero, zero_mul]
  · simp

theorem fiberSum_eq (n : ℕ) : fiberSum n = (fibers n).symm.toLinearMap := by
  classical
  have h : (fiberSum n).comp (fibers n).toLinearMap = LinearMap.id := by
    apply (HeckePBW.basis Complex n).ext
    rintro ⟨a,w⟩
    change fiberSum n (fibers n (HeckePBW.basis Complex n (a,w))) = _
    rw [fibers_basis, fiberSum_single, HeckePBW.polynomial_ordered, HeckePBW.basis_apply]
    rfl
  apply LinearMap.ext
  intro f
  simpa using congrArg (fun g : H n →ₗ[Complex] H n => g ((fibers n).symm f)) h

local instance (n : ℕ) : MulSemiringAction (W n) (HeckePBW.L Complex n) :=
  HeckePBW.fractionAction Complex n

theorem model_fiberSum (n : ℕ) (f : W n → P n) :
    HeckePBW.model Complex n (fiberSum n f) = HeckePBW.modelCombination Complex n f := by
  rw [fiberSum_apply, _root_.map_sum, HeckePBW.modelCombination_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [map_mul]
  exact congrArg (· * HeckePBW.imagePerm Complex n w)
    (DFunLike.congr_fun (HeckePBW.model_polynomial Complex n) (f w))

theorem model_injective (n : ℕ) : Function.Injective (HeckePBW.model Complex n) := by
  intro x y h
  have eq (x : H n) : HeckePBW.model Complex n x =
      HeckePBW.modelCombination Complex n (fibers n x) := by
    rw [← model_fiberSum, fiberSum_eq]
    simp
  rw [eq, eq] at h
  exact (fibers n).injective (HeckePBW.modelCombination_injective Complex n h)

theorem symmetricCentral (n : ℕ) (c : Z n) (x : H n) :
    dot n c.val * x = x * dot n c.val := by
  apply model_injective n
  simp only [map_mul]
  rw [show HeckePBW.model Complex n (dot n c.val) = HeckePBW.includePoly Complex n c.val
    from DFunLike.congr_fun (HeckePBW.model_polynomial Complex n) c.val]
  change Commute (SkewMonoidAlgebra.single (1 : W n)
    (algebraMap (P n) (HeckePBW.L Complex n) c.val)) (HeckePBW.model Complex n x)
  generalize HeckePBW.model Complex n x = y
  induction y using SkewMonoidAlgebra.induction_on with
  | zero => exact Commute.zero_right _
  | add f g hf hg => exact hf.add_right hg
  | single w z =>
    show _ * _ = _ * _
    rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single,
      one_smul, one_mul, mul_one, HeckePBW.smul_def, HeckePBW.permute_poly, c.property w,
      mul_comm]

abbrev heckeScalars (n : ℕ) : Algebra (Z n) (H n) :=
  RingHom.toAlgebra' ((dot n).comp (Subalgebra.val
    (MvPolynomial.symmetricSubalgebra (Fin n) Complex))).toRingHom (symmetricCentral n)

theorem centralPBW (n : ℕ) :
    letI := polynomialScalars n
    letI := heckeScalars n
    ∀ artin : Module.Basis (Artin n) (Z n) (P n),
    ∃ b : Module.Basis (Artin n × W n) (Z n) (H n),
      ∀ a w, b (a,w) = dot n (artin a) * perm n w := by
  classical
  letI := polynomialScalars n
  letI := heckeScalars n
  intro artin
  let f : (W n → P n) ≃ₗ[Z n] H n :=
    { (fibers n).symm.toEquiv with
      map_add' := (fibers n).symm.map_add
      map_smul' := by
        intro c v
        change (fibers n).symm (c • v) = c • (fibers n).symm v
        rw [← LinearEquiv.coe_coe, ← fiberSum_eq, fiberSum_apply, fiberSum_apply]
        change (∑ w, dot n (c • v w) * perm n w) =
          dot n c.val * (∑ w, dot n (v w) * perm n w)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro w _
        change dot n (c • v w) * perm n w = dot n c.val * (dot n (v w) * perm n w)
        change dot n (c.val * v w) * perm n w = _
        rw [map_mul, mul_assoc] }
  let reindex : (Σ _ : W n, Artin n) ≃ Artin n × W n :=
    (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)
  refine ⟨((Pi.basis fun _ : W n => artin).map f).reindex reindex, ?_⟩
  intro a w
  rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Pi.basis_apply]
  change (fibers n).symm (Pi.single w (artin a)) = _
  rw [← LinearEquiv.coe_coe, ← fiberSum_eq, fiberSum_single]

theorem cardArtin (n : ℕ) : Fintype.card (Artin n) = n.factorial := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 1)]
  exact Finset.prod_range_add_one_eq_factorial n

theorem cardPBW (n : ℕ) : Fintype.card (Artin n × W n) = n.factorial ^ 2 := by
  rw [Fintype.card_prod, cardArtin, Fintype.card_perm, Fintype.card_fin, pow_two]

end
end CentreCollapse

namespace CentreCollapse
open scoped BigOperators
noncomputable section
open Polynomial

local instance (n : ℕ) : Algebra (Z n) (P n) := polynomialScalars n

def artinMonomial (n : ℕ) (a : Artin n) : P n :=
  ∏ i : Fin n, MvPolynomial.X i ^ (a i).val

def suffix (n k : ℕ) : Subalgebra (Z n) (P n) :=
  Algebra.adjoin (Z n) {p | ∃ i : Fin n, k ≤ i.val ∧ p = MvPolynomial.X i}

theorem suffix_le (n : ℕ) {a b : ℕ} (h : a ≤ b) : suffix n b ≤ suffix n a := by
  apply Algebra.adjoin_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, h.trans hi, rfl⟩

theorem X_mem_suffix (n k : ℕ) (i : Fin n) (hi : k ≤ i.val) :
    MvPolynomial.X i ∈ suffix n k := Algebra.subset_adjoin ⟨i, hi, rfl⟩

def rootPoly (n k : ℕ) (hk : k ≤ n) : Polynomial (P n) :=
  ∏ i : Fin k, (X - C (MvPolynomial.X (Fin.castLE hk i)))

theorem rootPoly_step (n k : ℕ) (hk : k + 1 ≤ n) :
    rootPoly n (k + 1) hk =
      (X - C (MvPolynomial.X (⟨k, by omega⟩ : Fin n))) * rootPoly n k (by omega) := by
  unfold rootPoly
  rw [Fin.prod_univ_castSucc, mul_comm]
  rfl

theorem rootPoly_monic (n k : ℕ) (hk : k ≤ n) : (rootPoly n k hk).Monic :=
  Polynomial.monic_prod_X_sub_C _ _

theorem rootPoly_degree (n k : ℕ) (hk : k ≤ n) :
    (rootPoly n k hk).natDegree = k := by
  unfold rootPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

theorem rootPoly_lift (n k : ℕ) (hk : k ≤ n) :
    ∃ q : Polynomial (suffix n k), q.map (suffix n k).val.toRingHom = rootPoly n k hk := by
  classical
  induction hk using Nat.decreasingInduction with
  | self =>
    apply (Polynomial.mem_lifts _).mp
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    have hsym : (rootPoly n n le_rfl).coeff j ∈ MvPolynomial.symmetricSubalgebra (Fin n) Complex := by
      intro w
      have hpoly :
          (rootPoly n n le_rfl).map (MvPolynomial.rename w).toRingHom =
            rootPoly n n le_rfl := by
        unfold rootPoly
        rw [Polynomial.map_prod]
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        let fac (i : Fin n) : Polynomial (P n) := X - C (MvPolynomial.X i)
        refine (Finset.prod_congr rfl ?_).trans (Equiv.prod_comp w fac)
        intro i _
        exact congrArg (fun p : P n => (X : Polynomial (P n)) - C p)
          (MvPolynomial.rename_X (R := Complex) w i)
      change (MvPolynomial.rename w).toRingHom ((rootPoly n n le_rfl).coeff j) = _
      rw [← Polynomial.coeff_map, hpoly]
    exact ⟨⟨_, (suffix n n).algebraMap_mem ⟨_, hsym⟩⟩, rfl⟩
  | of_succ k hk ih =>
    obtain ⟨p,hp⟩ := ih
    letI : Ring ↥(suffix n k) := (suffix n k).toRing
    letI : Ring ↥(suffix n (k+1)) := (suffix n (k+1)).toRing
    let incl : suffix n (k+1) →ₐ[Z n] suffix n k :=
      Subalgebra.inclusion (suffix_le n (Nat.le_succ k))
    let i : Fin n := ⟨k, by omega⟩
    let x : suffix n k := ⟨MvPolynomial.X i, X_mem_suffix n k i le_rfl⟩
    let d : Polynomial (suffix n k) := (X : Polynomial (suffix n k)) - C x
    refine ⟨p.map incl.toRingHom /ₘ d, ?_⟩
    rw [Polynomial.map_divByMonic _ (monic_X_sub_C x), Polynomial.map_map]
    change p.map (suffix n (k+1)).val.toRingHom /ₘ (d.map (suffix n k).val.toRingHom) = _
    rw [hp, rootPoly_step n k (by omega)]
    change (X - C (MvPolynomial.X i)) * _ /ₘ _ = _
    rw [show d.map (suffix n k).val.toRingHom = X - C (MvPolynomial.X i) by simp [d, x],
      Polynomial.mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

def restrictedArtin (n k : ℕ) : Set (P n) :=
  {p | ∃ a : Artin n, (∀ i : Fin n, i.val < k → (a i).val = 0) ∧ p = artinMonomial n a}

def evalAtStage (n k : ℕ) (i : Fin n) : Polynomial (suffix n (k+1)) →ₐ[Z n] P n :=
  { Polynomial.eval₂RingHom (suffix n (k+1)).val.toRingHom (MvPolynomial.X i) with
    commutes' c := by
      change Polynomial.eval₂ (suffix n (k+1)).val.toRingHom (MvPolynomial.X i)
        (C (algebraMap (Z n) (suffix n (k+1)) c)) = _
      exact Polynomial.eval₂_C _ _ }

theorem suffix_eval (n k : ℕ) (hk : k < n) {p : P n} (hp : p ∈ suffix n k) :
    p ∈ (evalAtStage n k ⟨k,hk⟩).range := by
  apply Algebra.adjoin_le _ hp
  rintro _ ⟨i,hi,rfl⟩
  rcases (show i.val = k ∨ k+1 ≤ i.val by omega) with he | he
  · have e : i = (⟨k,hk⟩ : Fin n) := Fin.ext he
    subst i
    exact ⟨X, Polynomial.eval₂_X _ _⟩
  · exact ⟨C ⟨_, X_mem_suffix n (k+1) i he⟩, Polynomial.eval₂_C _ _⟩

theorem restricted_mul (n k : ℕ) (i : Fin n) (hi : i.val = k)
    (b : ℕ) (hb : b < k+1) {p : P n}
    (hp : p ∈ Submodule.span (Z n) (restrictedArtin n (k+1))) :
    p * MvPolynomial.X i ^ b ∈ Submodule.span (Z n) (restrictedArtin n k) := by
  classical
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨a,ha,rfl⟩ := hp
    let a' : Artin n := Function.update a i (⟨b, by omega⟩ : Fin (i.val+1))
    apply Submodule.subset_span
    refine ⟨a', ?_, ?_⟩
    · intro j hj
      have hne : j ≠ i := fun e => by subst j; omega
      simp only [a', Function.update_of_ne hne]
      exact ha j (by omega)
    · have hz : (a i).val = 0 := ha i (by omega)
      unfold artinMonomial
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [a', Function.update_self, hz, pow_zero, one_mul]
      rw [mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  | zero => simp
  | add p q _ _ ihp ihq => rw [add_mul]; exact Submodule.add_mem _ ihp ihq
  | smul c p _ ih =>
    change (c.val * p) * MvPolynomial.X i ^ b ∈ _
    rw [mul_assoc]
    exact Submodule.smul_mem _ c ih

theorem eval_root_sum {S T : Type*} [CommRing S] [CommRing T]
    (inc : S →+* T) (x : T) (f q : Polynomial S) (m : ℕ)
    (hm : q.Monic) (hr : q.eval₂ inc x = 0) (hm' : 0 < m) (hd : q.natDegree = m) :
    f.eval₂ inc x = ∑ b ∈ Finset.range m, inc ((f %ₘ q).coeff b) * x ^ b := by
  have hn : q ≠ 1 := by
    intro h
    simp [h] at hd
    omega
  have hdeg : (f %ₘ q).natDegree < m := by
    rw [← hd]
    exact Polynomial.natDegree_modByMonic_lt f hm hn
  calc
    _ = (f %ₘ q).eval₂ inc x := (Polynomial.eval₂_modByMonic_eq_self_of_root hr).symm
    _ = _ := Polynomial.eval₂_eq_sum_range' inc hdeg x

set_option maxHeartbeats 2000000 in
theorem suffix_span (n k : ℕ) (hk : k ≤ n) :
    (suffix n k : Set (P n)) ⊆ Submodule.span (Z n) (restrictedArtin n k) := by
  classical
  induction hk using Nat.decreasingInduction with
  | self =>
    intro p hp
    have e : suffix n n = ⊥ := by
      unfold suffix
      rw [show {p : P n | ∃ i : Fin n, n ≤ i.val ∧ p = MvPolynomial.X i} = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨i,hi,_⟩; exact (Nat.not_le_of_lt i.isLt) hi)]
      exact Algebra.adjoin_empty (Z n) (P n)
    change p ∈ suffix n n at hp
    rw [e, Algebra.mem_bot] at hp
    obtain ⟨c,rfl⟩ := hp
    have hm : (1 : P n) ∈ Submodule.span (Z n) (restrictedArtin n n) :=
      Submodule.subset_span ⟨fun _ => 0, fun _ _ => rfl, by simp [artinMonomial]⟩
    have hs := Submodule.smul_mem (Submodule.span (Z n) (restrictedArtin n n)) c hm
    change c.val * (1 : P n) ∈ _ at hs
    rwa [mul_one] at hs
  | of_succ k hk ih =>
    letI : Ring ↥(suffix n (k+1)) := (suffix n (k+1)).toRing
    intro p hp
    let i : Fin n := ⟨k, by omega⟩
    obtain ⟨f, hf⟩ := suffix_eval n k (by omega) hp
    obtain ⟨q,hq⟩ := rootPoly_lift n (k+1) (by omega)
    let inc := (suffix n (k+1)).val.toRingHom
    have hm : q.Monic := by
      apply Polynomial.monic_of_injective (f := inc) Subtype.val_injective
      change (q.map (suffix n (k+1)).val.toRingHom).Monic
      rw [hq]
      exact rootPoly_monic n (k+1) (by omega)
    let roots := rootPoly n (k+1) (by omega)
    have hroot : roots.eval (MvPolynomial.X i) = 0 := by
      change (rootPoly n (k+1) (by omega)).eval (MvPolynomial.X i) = 0
      rw [rootPoly_step n k (by omega), Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]
    have hrem : (f %ₘ q).map inc = f.map inc %ₘ roots := by
      rw [Polynomial.map_modByMonic inc hm]
      exact congrArg ((f.map inc) %ₘ ·) hq
    have hexpand :
        f.eval₂ inc (MvPolynomial.X i) =
          ∑ b ∈ Finset.range (k+1), inc ((f %ₘ q).coeff b) * MvPolynomial.X i ^ b := by
      rw [← Polynomial.eval_map]
      have h := eval_root_sum (RingHom.id (P n)) (MvPolynomial.X i) (f.map inc) roots
        (k+1) (rootPoly_monic n (k+1) (by omega)) hroot (Nat.zero_lt_succ k)
        (rootPoly_degree n (k+1) (by omega))
      rw [Polynomial.eval₂_id] at h
      rw [h]
      apply Finset.sum_congr rfl
      intro b _
      rw [← hrem, Polynomial.coeff_map]
      rfl
    rw [← hf]
    change f.eval₂ inc (MvPolynomial.X i) ∈ _
    rw [hexpand]
    apply Submodule.sum_mem
    intro b hb
    exact restricted_mul n k i rfl b (Finset.mem_range.mp hb) (ih ((f %ₘ q).coeff b).property)

theorem artin_spans (n : ℕ) : Submodule.span (Z n) (Set.range (artinMonomial n)) = ⊤ := by
  have htop : suffix n 0 = ⊤ := by
    apply top_unique
    have h : Algebra.adjoin Complex (Set.range (MvPolynomial.X : Fin n → P n)) ≤
        (suffix n 0).restrictScalars Complex := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact X_mem_suffix n 0 i (Nat.zero_le _)
    rw [MvPolynomial.adjoin_range_X] at h
    intro p _
    exact h (by trivial)
  apply top_unique
  intro p _
  have h := suffix_span n 0 (Nat.zero_le _) (show p ∈ suffix n 0 by rw [htop]; trivial)
  exact Submodule.span_mono (by rintro _ ⟨a,_,rfl⟩; exact ⟨a,rfl⟩) h

/- §4 invokes the freeness of the Artin basis. The spanning part uses
   descending monic-root reduction. For independence we use Dedekind
   independence on the square permutation-evaluation matrix in place
   of a separate count of conjugate roots at each stage. -/
set_option maxHeartbeats 1200000 in
theorem artin_independent (n : ℕ) : LinearIndependent (Z n) (artinMonomial n) := by
  classical
  let F := HeckePBW.L Complex n
  let j : P n →+* F := algebraMap (P n) F
  let evRing (w : W n) := j.comp (MvPolynomial.rename w).toRingHom
  let ev (w : W n) := (evRing w).toMonoidHom
  have ev_inj : Function.Injective ev := by
    intro w u h
    apply Equiv.ext
    intro i
    have hh := DFunLike.congr_fun h (MvPolynomial.X i : P n)
    change j (MvPolynomial.rename w (MvPolynomial.X i)) =
      j (MvPolynomial.rename u (MvPolynomial.X i)) at hh
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X] at hh
    exact MvPolynomial.X_injective (σ := Fin n) (R := Complex) ((IsFractionRing.injective (P n) F) hh)
  have hev : LinearIndependent F (fun w : W n => (ev w : P n → F)) :=
    (linearIndependent_monoidHom (P n) F).comp ev ev_inj
  have ev_smul (w : W n) (c : Z n) (p : P n) :
      evRing w (c • p) = j c.val * evRing w p := by
    change j (MvPolynomial.rename w (c.val * p)) = _
    rw [map_mul, map_mul, c.property w]
    rfl
  let e : Artin n ≃ W n := Fintype.equivOfCardEq (by
    rw [cardArtin, Fintype.card_perm, Fintype.card_fin])
  let A : Matrix (W n) (W n) F := fun w a => evRing w (artinMonomial n (e.symm a))
  have hrows : LinearIndependent F A.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hev c
    funext p
    have hp : p ∈ Submodule.span (Z n) (Set.range (artinMonomial n)) := by
      rw [artin_spans]
      exact Submodule.mem_top
    obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun (Z n)).mp hp
    have hz (a : Artin n) : (∑ w : W n, c w * evRing w (artinMonomial n a)) = 0 := by
      simpa [A, Matrix.row, Finset.sum_apply] using congrFun hc (e a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change (∑ w : W n, c w * evRing w p) = 0
    rw [← hd]
    simp only [_root_.map_sum, ev_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    simp_rw [mul_left_comm (c _) (j (d a).val)]
    rw [← Finset.mul_sum, hz, mul_zero]
  have hcols : LinearIndependent F A.col := Matrix.linearIndependent_col_iff_row.mpr hrows
  have hb := hcols.comp e e.injective
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  have hzero : ∑ b, j (c b).val • A.col (e b) = 0 := by
    funext w
    have h := congrArg (evRing w) hc
    simp only [_root_.map_sum, ev_smul, map_zero] at h
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change (∑ b, j (c b).val * evRing w (artinMonomial n (e.symm (e b)))) = 0
    simpa only [Equiv.symm_apply_apply] using h
  have hz := Fintype.linearIndependent_iff.mp hb (fun b => j (c b).val) hzero a
  apply Subtype.ext
  change (c a).val = (0 : P n)
  apply (IsFractionRing.injective (P n) F)
  change j (c a).val = j 0
  rw [map_zero]
  exact hz

def artinBasis (n : ℕ) : Module.Basis (Artin n) (Z n) (P n) :=
  Module.Basis.mk (artin_independent n) ((artin_spans n).ge)

theorem artinBasis_apply (n : ℕ) (a : Artin n) : artinBasis n a = artinMonomial n a :=
  Module.Basis.mk_apply _ _ _

end
end CentreCollapse

namespace CentreCollapse
open scoped BigOperators
open MvPolynomial
noncomputable section

namespace Division

abbrev Exponent (n : ℕ) := Fin n →₀ ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) Complex
variable {n : ℕ} {I : Type*} [Fintype I]

abbrev TermKey (m : MonomialOrder (Fin n)) := Fin (Fintype.card I) ×ₗ m.syn

def key (m : MonomialOrder (Fin n)) (i : I) (a : Exponent n) : TermKey (I := I) m :=
  toLex (Fintype.equivFin I i, m.toSyn a)

theorem key_le (m : MonomialOrder (Fin n)) (i j : I) (a b : Exponent n) :
    key m j b ≤ key m i a ↔ Fintype.equivFin I j < Fintype.equivFin I i ∨
      j = i ∧ m.toSyn b ≤ m.toSyn a := by
  simp only [key, Prod.Lex.toLex_le_toLex, Equiv.apply_eq_iff_eq]

theorem key_injective (m : MonomialOrder (Fin n)) {i j : I} {a b : Exponent n}
    (h : key m j b = key m i a) : j = i ∧ b = a := by
  obtain ⟨hp,hq⟩ := Prod.mk.inj (toLex.injective h)
  exact ⟨(Fintype.equivFin I).injective hp, m.toSyn.injective hq⟩

def Leads (m : MonomialOrder (Fin n)) (v : I → Poly n) (i : I) (a : Exponent n) : Prop :=
  (v i).coeff a ≠ 0 ∧ ∀ j b, (v j).coeff b ≠ 0 → key m j b ≤ key m i a

theorem leads_iff (m : MonomialOrder (Fin n)) (v : I → Poly n) (i : I) (a : Exponent n) :
    Leads m v i a ↔ (v i).coeff a ≠ 0 ∧ ∀ j b, (v j).coeff b ≠ 0 →
      Fintype.equivFin I j < Fintype.equivFin I i ∨ j = i ∧ m.toSyn b ≤ m.toSyn a := by
  simp only [Leads, key_le]

theorem exists_key_max (m : MonomialOrder (Fin n)) (v : I → Poly n)
    (S : I → Exponent n → Prop) (hn : ∃ i a, (v i).coeff a ≠ 0 ∧ S i a) :
    ∃ i a, (v i).coeff a ≠ 0 ∧ S i a ∧
      ∀ j b, (v j).coeff b ≠ 0 → S j b → key m j b ≤ key m i a := by
  classical
  let s := (Finset.univ.sigma fun i : I => (v i).support).filter
    (fun p => S p.1 p.2)
  have hs (i : I) (a : Exponent n) : (⟨i,a⟩ : Σ _ : I, Exponent n) ∈ s ↔
      (v i).coeff a ≠ 0 ∧ S i a := by
    simp [s, MvPolynomial.mem_support_iff]
  obtain ⟨i,a,hi⟩ := hn
  obtain ⟨⟨j,b⟩, hj, hmax⟩ := Finset.exists_max_image s (fun p => key m p.1 p.2)
    ⟨⟨i,a⟩, (hs i a).2 hi⟩
  exact ⟨j,b,(hs j b).1 hj |>.1,(hs j b).1 hj |>.2,
    fun j' b' hb hs' => hmax ⟨j',b'⟩ ((hs j' b').2 ⟨hb,hs'⟩)⟩

theorem exists_leads (m : MonomialOrder (Fin n)) {v : I → Poly n} (h : v ≠ 0) :
    ∃ i a, Leads m v i a := by
  have hn : ∃ i a, (v i).coeff a ≠ 0 ∧ True := by
    by_contra! hz
    apply h
    funext i
    apply MvPolynomial.ext
    intro a
    simpa using hz i a
  obtain ⟨i,a,ha,_,hm⟩ := exists_key_max m v (fun _ _ => True) hn
  exact ⟨i,a,ha,fun j b hb => hm j b hb trivial⟩

local instance exponentWQO (n : ℕ) : WellQuasiOrderedLE (Exponent n) := by
  let f : (Fin n → ℕ) → Exponent n := Finsupp.equivFunOnFinite.symm
  exact Monotone.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective
    (f := f) (fun _ _ h => h) Finsupp.equivFunOnFinite.symm.surjective

theorem finiteLeads (m : MonomialOrder (Fin n)) (M : Submodule (Poly n) (I → Poly n)) :
    ∃ (k : ℕ) (g : Fin k → I → Poly n),
      (∀ l, g l ∈ M) ∧
      ∀ v ∈ M, ∀ i a, Leads m v i a → ∃ l b, Leads m (g l) i b ∧ b ≤ a := by
  classical
  let A (i : I) : Set (Exponent n) := {a | ∃ v ∈ M, Leads m v i a}
  let B (i : I) := {a : Exponent n | Minimal (· ∈ A i) a}
  have hB (i : I) : (B i).Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hn hab
    exact hn (le_antisymm hab (hb.le_of_le ha.prop hab))
  haveI (i : I) : Fintype (B i) := (hB i).fintype
  let D := Σ i : I, B i
  let e := (Fintype.equivFin D).symm
  have hw (d : D) : ∃ v ∈ M, Leads m v d.1 d.2.val := d.2.property.prop
  let g (l : Fin (Fintype.card D)) := (hw (e l)).choose
  have hg (l : Fin (Fintype.card D)) := (hw (e l)).choose_spec
  refine ⟨Fintype.card D, g, fun l => (hg l).1, ?_⟩
  intro v hv i a ha
  let S := {b | b ∈ A i ∧ b ≤ a}
  obtain ⟨b,hb⟩ := WellFoundedLT.exists_minimal inferInstance S ⟨a,⟨⟨v,hv,ha⟩,le_rfl⟩⟩
  have hb' : b ∈ B i := by
    refine ⟨hb.prop.1, ?_⟩
    intro c hc hcb
    exact hb.le_of_le ⟨hc, hcb.trans hb.prop.2⟩ hcb
  let l := e.symm ⟨i,⟨b,hb'⟩⟩
  have he : e l = ⟨i,⟨b,hb'⟩⟩ := e.apply_symm_apply _
  have h := (hg l).2
  rw [he] at h
  refine ⟨l,b,?_,hb.prop.2⟩
  dsimp [g]
  rw [he]
  exact h

theorem multiply_leading (m : MonomialOrder (Fin n)) {g : I → Poly n} {i : I}
    {a b : Exponent n} (hg : Leads m g i b) (hba : b ≤ a) (c : Complex)
    (hc : c ≠ 0) :
    let u : I → Poly n := monomial (a-b) (c / (g i).coeff b) • g
    (u i).coeff a = c ∧ Leads m u i a := by
  intro u
  have he : a - b + b = a := tsub_add_cancel_of_le hba
  have hcoe : (u i).coeff a = c := by
    change (monomial (a-b) (c / (g i).coeff b) * g i).coeff a = c
    generalize a-b = d at he ⊢
    rw [← he, MvPolynomial.coeff_monomial_mul, div_mul_cancel₀ _ hg.1]
  refine ⟨hcoe, hcoe.symm ▸ hc, ?_⟩
  intro j d hd
  change (monomial (a-b) (c / (g i).coeff b) * g j).coeff d ≠ 0 at hd
  rw [MvPolynomial.coeff_monomial_mul'] at hd
  split at hd
  next hd' =>
    have h := (key_le m i j b (d-(a-b))).1 (hg.2 j _ (right_ne_zero_of_mul hd))
    apply (key_le m i j a d).2
    rcases h with h | ⟨rfl,h⟩
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_⟩
      have hh := add_le_add_right h (m.toSyn (a-b))
      rw [← map_add, add_tsub_cancel_of_le hd', ← map_add, he] at hh
      exact hh
  next => exact (hd rfl).elim

/- Reduce the greatest reducible term. Terms above it are left in place and
   already satisfy the desired condition on the remainder. -/
theorem divide (m : MonomialOrder (Fin n)) {k : ℕ} (g : Fin k → I → Poly n) (v : I → Poly n) :
    ∃ (q : Fin k → Poly n) (r : I → Poly n),
      v = (∑ l, q l • g l) + r ∧
      ∀ i a, (r i).coeff a ≠ 0 → ¬ ∃ l b, Leads m (g l) i b ∧ b ≤ a := by
  classical
  let Red (i : I) (a : Exponent n) := ∃ l b, Leads m (g l) i b ∧ b ≤ a
  let goal (v : I → Poly n) := ∃ (q : Fin k → Poly n) (r : I → Poly n),
    v = (∑ l, q l • g l) + r ∧ ∀ i a, (r i).coeff a ≠ 0 → ¬ Red i a
  have hzero (w : I → Poly n) (hw : ¬ ∃ i a, (w i).coeff a ≠ 0 ∧ Red i a) : goal w :=
    ⟨0,w,by simp,fun i a hi hr => hw ⟨i,a,hi,hr⟩⟩
  have step : ∀ t : TermKey (I := I) m, ∀ w : I → Poly n,
      (∀ i a, (w i).coeff a ≠ 0 → Red i a → key m i a ≤ t) → goal w := by
    intro t
    induction t using WellFounded.induction (wellFounded_lt (α := TermKey (I := I) m)) with
    | h t ih =>
      intro w hw
      by_cases hn : ∃ i a, (w i).coeff a ≠ 0 ∧ Red i a
      · obtain ⟨i,a,ha,⟨l,b,hgl,hba⟩,hmax⟩ := exists_key_max m w Red hn
        let p := monomial (a-b) ((w i).coeff a / (g l i).coeff b)
        let u : I → Poly n := p • g l
        obtain ⟨hcoeff,hul⟩ := multiply_leading m hgl hba _ ha
        have hdecrease (j : I) (d : Exponent n) (hd : ((w-u) j).coeff d ≠ 0)
            (hr : Red j d) : key m j d < key m i a := by
          have hle : key m j d ≤ key m i a := by
            by_cases hz : (w j).coeff d = 0
            · have hu : (u j).coeff d ≠ 0 := by
                intro h
                exact hd (by simp [Pi.sub_apply, hz, h])
              exact hul.2 j d hu
            · exact hmax j d hz hr
          refine lt_of_le_of_ne hle (fun he => ?_)
          obtain ⟨rfl,rfl⟩ := key_injective m he
          apply hd
          change (w j - u j).coeff d = 0
          rw [MvPolynomial.coeff_sub, show (u j).coeff d = _ from hcoeff, sub_self]
        have hprev : goal (w-u) := by
          by_cases hn' : ∃ j d, ((w-u) j).coeff d ≠ 0 ∧ Red j d
          · obtain ⟨j,d,hd,hr,hm⟩ := exists_key_max m (w-u) Red hn'
            exact ih (key m j d)
              ((hdecrease j d hd hr).trans_le (hw i a ha ⟨l,b,hgl,hba⟩)) _ hm
          · exact hzero (w-u) hn'
        obtain ⟨q,r,hq,hred⟩ := hprev
        refine ⟨fun j => q j + if j = l then p else 0,r,?_,hred⟩
        calc
          w = (w-u) + u := (sub_add_cancel _ _).symm
          _ = ((∑ j, q j • g j) + r) + u := by rw [hq]
          _ = (∑ j, (q j + if j = l then p else 0) • g j) + r := by
            simp [add_smul, Finset.sum_add_distrib, ite_smul, u, add_right_comm]
      · exact hzero w hn
  by_cases hn : ∃ i a, (v i).coeff a ≠ 0 ∧ Red i a
  · obtain ⟨i,a,_,_,hm⟩ := exists_key_max m v Red hn
    exact step (key m i a) v hm
  · exact hzero v hn

end Division
end
end CentreCollapse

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

theorem PolynomialCollapseOverTheCentre : (
∀ (n : Nat), 0 < n →
  let G := Sum (Fin n) (Fin (n - 1))
  let presentation := _root_.DegenerateAffineHeckeAlgebra.{0} n
  let H := RingCon.Quotient (TwoSidedIdeal.ringCon presentation.1)
  let x : Fin n → H := fun i => presentation.2.1 (FreeAlgebra.ι Complex (Sum.inl i : G))
  let s : Fin (n - 1) → H := fun i => presentation.2.1 (FreeAlgebra.ι Complex (Sum.inr i : G))
  let lo : Fin (n - 1) → Fin n :=
    fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
  let hi : Fin (n - 1) → Fin n := fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
  let Pn := MvPolynomial (Fin n) Complex
  let symmetry := MvPolynomial.symmetricSubalgebra (Fin n) Complex
  let Z := ↥symmetry
  let Artin := (i : Fin n) → Fin (i.val + 1)
  let W := Equiv.Perm (Fin n)
  let I := Artin × W
  let artinMonomial : Artin → Pn := fun a =>
    Finset.prod Finset.univ (fun i : Fin n => MvPolynomial.X i ^ (a i).val)
  ∃ (dot : AlgHom Complex Pn H) (perm : MonoidHom W H),
    (∀ i : Fin n, dot (MvPolynomial.X i) = x i) ∧
    Function.Injective dot ∧
    (∀ i : Fin (n - 1), perm (Equiv.swap (lo i) (hi i)) = s i) ∧
    ∃ central : ∀ (c : Z) (y : H), dot c.val * y = y * dot c.val,
      letI : Algebra Z Pn := RingHom.toAlgebra (Subalgebra.val symmetry).toRingHom
      letI : Algebra Z H :=
        RingHom.toAlgebra' (AlgHom.comp dot (Subalgebra.val symmetry)).toRingHom central
      ∃ (artin : Module.Basis Artin Z Pn) (pbw : Module.Basis I Z H),
        Fintype.card Artin = Nat.factorial n ∧
        Fintype.card I = (Nat.factorial n)^2 ∧
        (∀ a : Artin, artin a = artinMonomial a) ∧
        (∀ (a : Artin) (w : W), pbw (a, w) = dot (artin a) * perm w) ∧
        ∃ parameter : AlgEquiv Complex Z Pn,
          let Partition := {d : YoungDiagram // YoungDiagram.card d = n}
          let Cell := Nat × Nat
          let Cells := fun d : Partition => YoungDiagram.cells d.val
          let Std := fun d : Partition =>
            {t : {c : Cell // c ∈ Cells d} ≃ Fin n //
              (∀ (i j : Nat) (h : (i, j) ∈ Cells d) (hr : (i, j + 1) ∈ Cells d),
                t ⟨(i, j), h⟩ < t ⟨(i, j + 1), hr⟩) ∧
              (∀ (i j : Nat) (h : (i, j) ∈ Cells d) (hc : (i + 1, j) ∈ Cells d),
                t ⟨(i, j), h⟩ < t ⟨(i + 1, j), hc⟩)}
          let prefixSum := fun (d : Partition) (k : Nat) =>
            Finset.sum (Finset.range k) (YoungDiagram.rowLen d.val)
          let strictDom := fun a b : Partition =>
            a ≠ b ∧ ∀ k : Nat, prefixSum a k ≤ prefixSum b k
          let cover := fun a b : Partition =>
            strictDom a b ∧ ¬ ∃ d : Partition, strictDom a d ∧ strictDom d b
          let content : Cell → Int := fun c => Int.ofNat c.2 - Int.ofNat c.1
          let addableContents := fun cells : Finset Cell =>
            let candidates :=
              insert (0, 0) (Finset.image (fun c : Cell => (c.1, c.2 + 1)) cells ∪
                Finset.image (fun c : Cell => (c.1 + 1, c.2)) cells)
            Finset.image content (Finset.filter (fun c : Cell =>
              c ∉ cells ∧ (c.1 = 0 ∨ (c.1 - 1, c.2) ∈ cells) ∧
                (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ cells)) candidates)
          let projector := fun (rowColumn : Bool) (d : Partition) (U : Std d) =>
            let cellAt : Fin n → Cell := fun i => (Equiv.symm U.val i).val
            if rowColumn = true then
              let rows := Finset.filter
                (fun w : W => ∀ k : Fin n, (cellAt (w k)).1 = (cellAt k).1) Finset.univ
              let cols := Finset.filter
                (fun w : W => ∀ k : Fin n, (cellAt (w k)).2 = (cellAt k).2) Finset.univ
              let hooks := Finset.prod (Cells d) (fun c =>
                YoungDiagram.rowLen d.val c.1 + YoungDiagram.colLen d.val c.2 -
                  (c.1 + c.2 + 1))
              ((Nat.cast hooks : Complex)⁻¹) •
                (Finset.sum rows (fun w => perm w) *
                  Finset.sum cols (fun w =>
                    (Int.cast (↑(Equiv.Perm.sign w) : Int) : Complex) • perm w))
            else
              List.prod (List.ofFn (fun k : Fin n =>
                let earlier := Finset.filter (fun i : Fin n => i < k) Finset.univ
                let previous := Finset.image cellAt earlier
                let others := Finset.erase (addableContents previous) (content (cellAt k))
                let J := Finset.sum earlier (fun i => perm (Equiv.swap i k))
                List.prod (List.map (fun a : Int =>
                  ((Int.cast (content (cellAt k) - a) : Complex)⁻¹) •
                    (J - (Int.cast a : H))) (Finset.sort others (fun a b => a ≤ b)))))
          let Coordinate := I → Pn
          let centralCoord : H → I → Z := fun y i => Module.Basis.repr pbw y i
          let coord : H → Coordinate := fun y i => parameter (centralCoord y i)
          let coordOrder := Fintype.equivFin I
          let order : MonomialOrder (Fin n) := MonomialOrder.degLex
          let supported := fun (v : Coordinate) (i : I) (a : Fin n →₀ Nat) =>
            AddMonoidAlgebra.coeff (v i) a ≠ 0
          let leading := fun (v : Coordinate) (i : I) (a : Fin n →₀ Nat) =>
            supported v i a ∧ ∀ (j : I) (b : Fin n →₀ Nat), supported v j b →
              coordOrder j < coordOrder i ∨ j = i ∧ order.toSyn b ≤ order.toSyn a
          (∀ i : Fin n, parameter.symm (MvPolynomial.X i) =
              ⟨MvPolynomial.esymm (Fin n) Complex (i.val + 1),
                MvPolynomial.esymm_isSymmetric (Fin n) Complex (i.val + 1)⟩) ∧
          ∀ (rowColumn : Bool) (lam mu nu : Partition), cover lam mu → cover mu nu →
            ∀ (T : Std lam) (S : Std mu) (R : Std nu),
              let eT := projector rowColumn lam T
              let eS := projector rowColumn mu S
              let eR := projector rowColumn nu R
              let sandwich := fun a : Artin => eT * dot (artin a) * eR
              let centralColumn := fun a : Artin => centralCoord (sandwich a)
              let centralSpan := Submodule.span Z (Set.range centralColumn)
              let column := fun a : Artin => coord (sandwich a)
              let M := Submodule.span Pn (Set.range column)
              ∃ (m : Nat) (g : Fin m → Coordinate) (lift : Fin m → Artin → Z),
                (∀ k : Fin m,
                  g k = Finset.sum Finset.univ (fun a : Artin => parameter (lift k a) • column a)) ∧
                (∀ v ∈ M, ∀ (i : I) (a : Fin n →₀ Nat), leading v i a →
                  ∃ (k : Fin m) (b : Fin n →₀ Nat), leading (g k) i b ∧ b ≤ a) ∧
                ∀ P Q : Pn,
                  let target := eT * dot P * eS * dot Q * eR
                  let v := coord target
                  let collapse := ∃ F : Pn, target = eT * dot F * eR
                  (collapse ↔ centralCoord target ∈ centralSpan) ∧
                  ∃ (q : Fin m → Pn) (r : Coordinate),
                    v = (Finset.sum Finset.univ (fun k : Fin m => q k • g k)) + r ∧
                    (∀ (i : I) (a : Fin n →₀ Nat), supported r i a →
                      ¬ ∃ (k : Fin m) (b : Fin n →₀ Nat), leading (g k) i b ∧ b ≤ a) ∧
                    (r = 0 ↔ collapse) ∧
                    (r = 0 →
                      let c := fun a : Artin => Finset.sum Finset.univ
                        (fun k : Fin m => parameter.symm (q k) * lift k a)
                      let F := Finset.sum Finset.univ (fun a : Artin => c a • artin a)
                      target = eT * dot F * eR)
) :=
(by
  classical
  intro n hn G presentation H x s lo hi Pn symmetry Z Artin W I artinMonomial
  -- Manuscript §4 replaces the symmetric-ideal inference in Fan Zhou,
  -- MathOverflow 469530, “Some further observations”. The manuscript gives
  -- the leading identity coefficient (X₁ - 2*X₂ + X₃)/18 of the three-strand
  -- column–hook corner; multiplying by X₁ + X₂ + X₃ leaves it nonzero by PBW.
  -- Keep symmetric polynomials as coefficients and test the original equality.
  -- https://mathoverflow.net/questions/469530
  -- The native PBW supplier uses this same quotient and these same generators.
  -- Its injective crossed-product model gives centrality from invariance
  -- under all permutations, supplying the coordinator's centrality bridge.
  refine ⟨CentreCollapse.dot n, CentreCollapse.perm n,
    DegenerateAffineHeckeAlgebra.polynomial_X Complex n,
    HeckePBW.polynomial_injective Complex n,
    DegenerateAffineHeckeAlgebra.permutation_adjacent Complex n,
    CentreCollapse.symmetricCentral n, ?_⟩
  obtain ⟨pbw,hpbw⟩ := CentreCollapse.centralPBW n (CentreCollapse.artinBasis n)
  refine ⟨CentreCollapse.artinBasis n, pbw, CentreCollapse.cardArtin n,
    CentreCollapse.cardPBW n, CentreCollapse.artinBasis_apply n, hpbw, ?_⟩
  let parameter := MvPolynomial.esymmAlgEquiv (Fin n) Complex (Fintype.card_fin n)
  refine ⟨parameter.symm, ?_⟩
  intro Partition Cell Cells Std prefixSum strictDom cover content addableContents projector
    Coordinate centralCoord coord coordOrder order supported leading
  refine ⟨?_, ?_⟩
  · intro i
    exact (parameter.symm_apply_eq.mp
      (MvPolynomial.esymmAlgEquiv_symm_apply (σ := Fin n) Complex (Fintype.card_fin n) i)).symm
  · intro rowColumn lam mu nu hlam hmu T S R eT eS eR
      columnSandwich centralColumn centralSpan column M
    obtain ⟨m,g,lift,hg,hm,htarget⟩ :=
      CentreCollapse.criterion (CentreCollapse.artinBasis n) pbw parameter.symm eT eR
    simp only [CentreCollapse.Lead, CentreCollapse.Division.leads_iff] at hm htarget
    refine ⟨m,g,lift,hg,hm,?_⟩
    intro P Q
    let t : CentreCollapse.H n := eT
    let s : CentreCollapse.H n := eS
    let r : CentreCollapse.H n := eR
    exact htarget (t * CentreCollapse.dot n P * s * CentreCollapse.dot n Q * r))

#print axioms PolynomialCollapseOverTheCentre
