import Fibers
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots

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
