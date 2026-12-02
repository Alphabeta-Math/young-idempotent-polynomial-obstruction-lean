import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Data.Finsupp.MonomialOrder.DegLex
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.Prod.Lex.Basic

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
