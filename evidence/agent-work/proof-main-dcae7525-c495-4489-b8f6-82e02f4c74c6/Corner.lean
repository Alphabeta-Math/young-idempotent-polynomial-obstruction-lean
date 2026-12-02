import Shapes

namespace SymIdealProof

open DegenerateAffineHeckeAlgebra HeckePBW BigOperators
noncomputable section

abbrev aSwap : Perm 3 := Equiv.swap 0 1
abbrev bSwap : Perm 3 := Equiv.swap 0 2

theorem column_rc : rc columnT = (6 : Complex)⁻¹ • ∑ w : Perm 3, sign w • G 3 w := by
  classical
  have hHook : hookProduct column = 6 := by
    simp only [hookProduct, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide
  have hR : perms (rows columnT) = {1} := by
    ext w
    rw [mem_perms, mem_rows]
    change (∀ i : Fin 3, (columnCells (w i)).1 = (columnCells i).1) ↔
      w ∈ ({1} : Finset (Perm 3))
    exact (by decide : ∀ w : Perm 3, (∀ i : Fin 3, (columnCells (w i)).1 = (columnCells i).1) ↔
      w ∈ ({1} : Finset (Perm 3))) w
  have hC : perms (cols columnT) = Finset.univ := by
    ext w
    rw [mem_perms, mem_cols]
    have hz : ∀ i : Fin 3, (columnCells i).2 = 0 := by decide
    constructor
    · intro _
      exact Finset.mem_univ _
    · intro _ i
      exact (hz (w i)).trans (hz i).symm
  simp [rc, hHook, rowSum, colSum, hR, hC]

theorem hook_rc : rc hookT = (3 : Complex)⁻¹ •
    ((1 + G 3 aSwap) * (1 - G 3 bSwap)) := by
  classical
  have hHook : hookProduct hook = 3 := by
    simp only [hookProduct, YoungDiagram.rowLen_eq_card, YoungDiagram.colLen_eq_card]
    decide
  have hR : perms (rows hookT) = {1, aSwap} := by
    ext w
    rw [mem_perms, mem_rows]
    change (∀ i : Fin 3, (hookCells (w i)).1 = (hookCells i).1) ↔
      w ∈ ({1, aSwap} : Finset (Perm 3))
    exact (by decide : ∀ w : Perm 3, (∀ i : Fin 3, (hookCells (w i)).1 = (hookCells i).1) ↔
      w ∈ ({1, aSwap} : Finset (Perm 3))) w
  have hC : perms (cols hookT) = {1, bSwap} := by
    ext w
    rw [mem_perms, mem_cols]
    change (∀ i : Fin 3, (hookCells (w i)).2 = (hookCells i).2) ↔
      w ∈ ({1, bSwap} : Finset (Perm 3))
    exact (by decide : ∀ w : Perm 3, (∀ i : Fin 3, (hookCells (w i)).2 = (hookCells i).2) ↔
      w ∈ ({1, bSwap} : Finset (Perm 3))) w
  have ha : (1 : Perm 3) ≠ aSwap := by decide
  have hb : (1 : Perm 3) ≠ bSwap := by decide
  have hsign1 : sign (1 : Perm 3) = 1 := by simp [sign]
  have hsignb : sign bSwap = -1 := sign_swap (by decide)
  simp only [rc, hHook, rowSum, colSum, hR, hC,
    Finset.sum_insert (Finset.notMem_singleton.mpr ha),
    Finset.sum_insert (Finset.notMem_singleton.mpr hb),
    Finset.sum_singleton, map_one, hsign1, hsignb, one_smul, neg_smul, sub_eq_add_neg]
  rfl

def threeCorner : H 3 := rc columnT * D 3 (MvPolynomial.X 0) * rc hookT

def lead : Poly 3 :=
  (18 : Complex)⁻¹ • (MvPolynomial.X 0 - 2 * MvPolynomial.X 1 + MvPolynomial.X 2)

def symmetricSum : Poly 3 := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2

def cornerTerm (v w : Perm 3) : H 3 :=
  G 3 w * DegenerateAffineHeckeAlgebra.dot Complex (0 : Fin 3) * G 3 v

def rightTerm (v : Perm 3) : H 3 := ∑ w : Perm 3, sign w • cornerTerm v w

theorem rightTerm_eq (v : Perm 3) :
    rightTerm v = ((∑ w : Perm 3, sign w • G 3 w) *
      DegenerateAffineHeckeAlgebra.dot Complex (0 : Fin 3)) * G 3 v := by
  simp only [rightTerm, cornerTerm, Finset.sum_mul, smul_mul_assoc]

theorem corner_expand : threeCorner =
    (18 : Complex)⁻¹ • (rightTerm 1 + rightTerm aSwap - rightTerm bSwap - rightTerm (aSwap * bSwap)) := by
  have hnorm : (3 : Complex)⁻¹ * (6 : Complex)⁻¹ = (18 : Complex)⁻¹ := by norm_num
  unfold threeCorner
  rw [column_rc, hook_rc, polynomial_X, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_smul, hnorm]
  simp only [rightTerm_eq, map_one, map_mul]
  congr 1
  simp only [mul_sub, mul_add, add_mul, one_mul, mul_one, mul_assoc]
  abel

def pbwCoord (a : Fin 3 →₀ Nat) (v : Perm 3) : H 3 →ₗ[Complex] Complex :=
  (Finsupp.lapply (Finsupp.equivFunOnFinite a, v)).comp (B 3).repr.toLinearMap

theorem right_wordSpan (n m : Nat) (v : Perm n) {y : H n}
    (hy : y ∈ wordSpan Complex n ⊤ m) : y * G n v ∈ wordSpan Complex n ⊤ m := by
  have hle : wordSpan Complex n ⊤ m ≤
      (wordSpan Complex n ⊤ m).comap (LinearMap.mulRight Complex (G n v)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, w, hl, hw, rfl⟩
    change (dotWord Complex n l * G n w) * G n v ∈ wordSpan Complex n ⊤ m
    rw [mul_assoc, ← map_mul]
    exact mem_wordSpan Complex n ⊤ m l (w * v) hl (Subgroup.mem_top _)
  exact hle hy

-- Ordering the single dot introduces only degree-zero terms. The
-- already checked crossing bound supplies this independently of the word.
theorem cornerTerm_error (v w : Perm 3) :
    cornerTerm v w - DegenerateAffineHeckeAlgebra.dot Complex (w 0) * G 3 (w * v) ∈
      wordSpan Complex 3 ⊤ 0 := by
  obtain ⟨l, hl⟩ := word_exists 3 w
  have hc := cross_permutation_bound Complex 3 ⊤ 0 l (fun i _ => Subgroup.mem_top _)
    [0] (by simp)
  rw [hl] at hc
  have he := right_wordSpan 3 0 v hc
  simpa [cornerTerm, dotWord, sub_mul, mul_assoc, map_mul] using he

theorem pbwCoord_dot (j : Fin 3) (u v : Perm 3) (a : Fin 3 →₀ Nat) :
    pbwCoord a v (DegenerateAffineHeckeAlgebra.dot Complex j * G 3 u) =
      if u = v then (MvPolynomial.X j : Poly 3).coeff a else 0 := by
  classical
  have he : (B 3) (Finsupp.equivFunOnFinite (Finsupp.single j 1), u) =
      DegenerateAffineHeckeAlgebra.dot Complex j * G 3 u := by
    rw [basis_apply, family]
    change ordered Complex 3 (Finsupp.equivFunOnFinite (Finsupp.single j 1)) * G 3 u = _
    have h := dotWord_ordered Complex 3 [j]
    change dotWord Complex 3 [j] =
      ordered Complex 3 (Finsupp.equivFunOnFinite (Finsupp.single j 1)) at h
    rw [← h]
    simp [dotWord]
  change (B 3).repr _ (Finsupp.equivFunOnFinite a, v) = _
  rw [← he, Module.Basis.repr_self, Finsupp.single_apply, MvPolynomial.coeff_X]
  by_cases huv : u = v <;>
    simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq, huv, and_true, and_false, if_true, if_false]

theorem pbwCoord_cornerTerm {a : Fin 3 →₀ Nat} (ha : 0 < a.degree) (t v w : Perm 3) :
    pbwCoord a t (cornerTerm v w) =
      if w * v = t then (MvPolynomial.X (w 0) : Poly 3).coeff a else 0 := by
  have hs := cornerTerm_error v w
  have hzero := repr_wordSpan_zero Complex 3 (B 3) (basis_apply Complex 3) ⊤ 0 hs
    (Finsupp.equivFunOnFinite a, t) (Or.inl (by simpa [Finsupp.degree_eq_sum] using ha))
  change pbwCoord a t (_ - _) = 0 at hzero
  rw [map_sub, sub_eq_zero] at hzero
  rw [hzero, pbwCoord_dot]

theorem corner_gt_one {a : Fin 3 →₀ Nat} (ha : 1 < a.degree) (t : Perm 3) :
    pbwCoord a t threeCorner = 0 := by
  classical
  have hz (w : Perm 3) : (MvPolynomial.X (w 0) : Poly 3).coeff a = 0 := by
    rw [MvPolynomial.coeff_X]
    split
    · rename_i he
      rw [← he, Finsupp.degree_single] at ha
      omega
    · rfl
  have hright (v : Perm 3) : pbwCoord a t (rightTerm v) = 0 := by
    simp [rightTerm, map_sum, map_smul, pbwCoord_cornerTerm (by omega : 0 < a.degree), hz]
  simp [corner_expand, hright]

theorem rightTerm_identity {a : Fin 3 →₀ Nat} (ha : 0 < a.degree) (v : Perm 3) :
    pbwCoord a 1 (rightTerm v) =
      sign v⁻¹ * (MvPolynomial.X (v⁻¹ 0) : Poly 3).coeff a := by
  classical
  simp only [rightTerm, map_sum, map_smul, smul_eq_mul, pbwCoord_cornerTerm ha]
  rw [Finset.sum_eq_single v⁻¹]
  · simp
  · intro w _ hw
    have hwv : w * v ≠ 1 := fun h => hw (eq_inv_of_mul_eq_one_left h)
    simp [hwv]
  · simp

theorem corner_identity {a : Fin 3 →₀ Nat} (ha : a.degree = 1) :
    pbwCoord a 1 threeCorner = lead.coeff a := by
  have ha' : 0 < a.degree := by omega
  have sa : sign aSwap = -1 := sign_swap (by decide)
  have sb : sign bSwap = -1 := sign_swap (by decide)
  have ia : aSwap⁻¹ = aSwap := by decide
  have ib : bSwap⁻¹ = bSwap := by decide
  have va : aSwap 0 = 1 := by decide
  have vb : bSwap 0 = 2 := by decide
  have vab : (bSwap * aSwap) 0 = 1 := by decide
  have htwo : (2 : Poly 3) * MvPolynomial.X 1 = MvPolynomial.X 1 + MvPolynomial.X 1 := two_mul _
  change pbwCoord a 1 threeCorner = MvPolynomial.lcoeff Complex a lead
  rw [corner_expand, lead, htwo]
  simp only [map_smul, map_add, map_sub, rightTerm_identity ha', inv_one, mul_inv_rev,
    ia, ib, sign_mul, sa, sb, va, vb, vab, MvPolynomial.lcoeff_apply]
  have hsign : sign (1 : Perm 3) = 1 := by simp [sign]
  rw [hsign]
  simp only [Equiv.Perm.one_apply, one_mul, neg_mul, mul_neg, neg_neg]
  congr 1
  ring

end
end SymIdealProof
