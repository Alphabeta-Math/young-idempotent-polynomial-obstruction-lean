import TauCeti.GroupTheory.Perm.Coxeter

set_option maxHeartbeats 2000000

private theorem symmetricCoxeter_sq_iff_comm {G : Type*} [Group G]
    (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (a * b) ^ 2 = 1 ↔ a * b = b * a := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hb)
  rw [pow_two, ← mul_inv_eq_one (a := a * b) (b := b * a), mul_inv_rev, ha', hb']

private theorem symmetricCoxeter_cube_iff_braid {G : Type*} [Group G]
    (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (a * b) ^ 3 = 1 ↔ a * b * a = b * a * b := by
  have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using ha)
  have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hb)
  rw [← mul_inv_eq_one (a := a * b * a) (b := b * a * b)]
  simp only [mul_inv_rev, ha', hb', pow_succ, pow_zero, one_mul, mul_assoc]

theorem SymmetricGroupCoxeterPresentation : (
∀ n : Nat,
  let s : Fin (n - 1) → FreeGroup (Fin (n - 1)) := FreeGroup.of
  let rels : Set (FreeGroup (Fin (n - 1))) :=
    {r |
      (∃ i : Fin (n - 1), r = s i ^ 2) ∨
      (∃ i j : Fin (n - 1), j.val = i.val + 1 ∧
        r = (s i * s j * s i) * (s j * s i * s j)⁻¹) ∨
      (∃ i j : Fin (n - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
        r = (s i * s j) * (s j * s i)⁻¹)}
  ∃ e : MulEquiv (PresentedGroup rels) (Equiv.Perm (Fin n)),
    ∀ i : Fin (n - 1),
      e (PresentedGroup.of (rels := rels) i) =
        Equiv.swap
          (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
          (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n)
) :=
(by
  intro n s rels
  classical
  let M := CoxeterMatrix.A (n - 1)
  let W := PresentedGroup rels
  let wordGen : Fin (n - 1) → W := PresentedGroup.of (rels := rels)
  let matrixGen : Fin (n - 1) → M.Group := M.simple
  have entry (i j : Fin (n - 1)) :
      M i j = if i = j then 1
        else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 := rfl
  have adjacent (i j : Fin (n - 1))
      (h : j.val + 1 = i.val ∨ i.val + 1 = j.val) : M i j = 3 := by
    have hij : i ≠ j := by
      rintro rfl
      omega
    simp only [entry, ite_eq_right hij, ite_eq_left h]
  have distant (i j : Fin (n - 1))
      (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) : M i j = 2 := by
    have hij : i ≠ j := by
      rintro rfl
      omega
    have hnot : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := by omega
    simp only [entry, ite_eq_right hij, ite_eq_right hnot]
  have matrix_sq (i : Fin (n - 1)) : matrixGen i ^ 2 = 1 :=
    M.toCoxeterSystem.simple_sq i
  have matrix_pow (i j : Fin (n - 1)) :
      (matrixGen i * matrixGen j) ^ M i j = 1 :=
    M.toCoxeterSystem.simple_mul_simple_pow i j

  -- Alphabeta Math step 1.1 uses the universal property after checking the relators.
  -- Apply that property first to Mathlib's matrix presentation, converting the two
  -- word equations using involutivity. TauCeti supplies the map to permutations below.
  have wordRelators (r : FreeGroup (Fin (n - 1))) (hr : r ∈ rels) :
      FreeGroup.lift matrixGen r = 1 := by
    rcases hr with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simpa only [s, map_pow, FreeGroup.lift_apply_of] using matrix_sq i
    · simp only [s, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      apply (symmetricCoxeter_cube_iff_braid _ _ (matrix_sq i) (matrix_sq j)).mp
      simpa only [adjacent i j (Or.inr hij.symm)] using matrix_pow i j
    · simp only [s, map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_one]
      apply (symmetricCoxeter_sq_iff_comm _ _ (matrix_sq i) (matrix_sq j)).mp
      simpa only [distant i j hij] using matrix_pow i j
  let f : W →* M.Group := PresentedGroup.toGroup wordRelators
  have f_gen (i : Fin (n - 1)) : f (wordGen i) = matrixGen i :=
    PresentedGroup.toGroup.of wordRelators

  have word_sq (i : Fin (n - 1)) : wordGen i ^ 2 = 1 := by
    have hm : FreeGroup.of i ^ 2 ∈ rels := Or.inl ⟨i, rfl⟩
    simpa only [map_pow, wordGen, PresentedGroup.of] using PresentedGroup.one_of_mem hm
  have word_braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
      wordGen i * wordGen j * wordGen i = wordGen j * wordGen i * wordGen j := by
    have hm : (FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ rels :=
      Or.inr (Or.inl ⟨i, j, h.symm, rfl⟩)
    simpa only [map_mul, wordGen, PresentedGroup.of] using
      PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
  have word_comm (i j : Fin (n - 1))
      (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
      wordGen i * wordGen j = wordGen j * wordGen i := by
    have hm : (FreeGroup.of i * FreeGroup.of j) * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈ rels :=
      Or.inr (Or.inr ⟨i, j, h, rfl⟩)
    simpa only [map_mul, wordGen, PresentedGroup.of] using
      PresentedGroup.mk_eq_mk_of_mul_inv_mem hm
  have matrixRelators (r : FreeGroup (Fin (n - 1))) (hr : r ∈ M.relationsSet) :
      FreeGroup.lift wordGen r = 1 := by
    obtain ⟨⟨i, j⟩, rfl⟩ := hr
    change FreeGroup.lift wordGen ((FreeGroup.of i * FreeGroup.of j) ^ M i j) = 1
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    by_cases heq : i = j
    · subst j
      rw [M.diagonal, pow_one, ← pow_two]
      exact word_sq i
    · by_cases hadj : j.val + 1 = i.val ∨ i.val + 1 = j.val
      · rw [adjacent i j hadj]
        apply (symmetricCoxeter_cube_iff_braid _ _ (word_sq i) (word_sq j)).mpr
        rcases hadj with h | h
        · exact (word_braid j i h).symm
        · exact word_braid i j h
      · have hval : i.val ≠ j.val := fun h => heq (Fin.ext h)
        have hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val := by omega
        rw [distant i j hfar]
        exact (symmetricCoxeter_sq_iff_comm _ _ (word_sq i) (word_sq j)).mpr
          (word_comm i j hfar)
  let g : M.Group →* W := PresentedGroup.toGroup matrixRelators
  have g_gen (i : Fin (n - 1)) : g (matrixGen i) = wordGen i :=
    PresentedGroup.toGroup.of matrixRelators

  have gf : g.comp f = MonoidHom.id W := by
    apply PresentedGroup.ext
    intro i
    change g (f (wordGen i)) = wordGen i
    rw [f_gen, g_gen]
  have fg : f.comp g = MonoidHom.id M.Group := by
    apply PresentedGroup.ext
    intro i
    change f (g (matrixGen i)) = matrixGen i
    rw [g_gen, f_gen]
  let compare : W ≃* M.Group :=
    { toFun := f
      invFun := g
      left_inv := fun x => DFunLike.congr_fun gf x
      right_inv := fun x => DFunLike.congr_fun fg x
      map_mul' := map_mul f }

  -- For steps 1.2 and 2.1 the English proof uses coset normal forms and counting.
  -- The checked TauCeti Coxeter system uses exchange to establish the permutation
  -- isomorphism, including step 1.1's generator assignment. It holds for every n,
  -- so step 3.1 is included with the empty generator type at n = 0 and n = 1.
  let cs := TauCeti.permCoxeterSystem n
  refine ⟨compare.trans cs.mulEquiv.symm, ?_⟩
  intro i
  change cs.mulEquiv.symm (f (wordGen i)) = _
  rw [f_gen]
  change cs.mulEquiv.symm (M.simple i) = _
  rw [CoxeterSystem.mulEquiv_symm_simple, TauCeti.permCoxeterSystem_simple,
    TauCeti.BraidGroup.transposition_eq_swap]
  -- The two strand indices agree definitionally on their natural-number values.
  congr 1)

#print axioms SymmetricGroupCoxeterPresentation
