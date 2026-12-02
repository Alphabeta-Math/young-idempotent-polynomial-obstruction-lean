by
  intro Shape Std Covers H dot reflection adjacent word e eval Csn tShape sShape rShape
  classical
  /-
  The proof of Xiao’s Theorem 4 uses the coinvariant quotient and
  representation of Lemma 2. SeminormalSeparatingCertificate verifies (16)–(18)
  for the recursive projectors on the layouts (6). Its cyclic-commutant
  argument from Lemma 3 gives vanishing on the entire algebra of polynomial
  operators, including arbitrary complex coefficients and degrees, and the
  functional takes value 1/3 on the target.

  The Lean connectors below identify the endpoint's adjacent-word sums
  with the group algebra map and its dot sums with polynomial evaluation.
  In Zhou, MathOverflow 469530, “Some further observations,” vanishing on
  symmetric polynomials was used to infer vanishing on their generated
  ideal. Manuscript §4 finds the nonzero identity-permutation coefficient
  (x₁ − 2x₂ + x₃)/18 in the leading symbol of the three-strand corner
  e_column x₁ e_hook. PBW preserves its nonvanishing after multiplication
  by x₁ + x₂ + x₃. Here equality is transported along a verified algebra
  homomorphism into the coinvariant model.
  -/
  let T : Std 4 tShape := ⟨SeminormalFailure.T, SeminormalFailure.standard_T⟩
  let S : Std 4 sShape := ⟨SeminormalFailure.S, SeminormalFailure.standard_S⟩
  let R : Std 4 rShape := ⟨SeminormalFailure.R, SeminormalFailure.standard_R⟩
  have hT : ∀ i : Fin 4, (Equiv.symm (Subtype.val T) i).val =
      ![(0, 0), (1, 0), (2, 0), (0, 1)] i := fun _ => rfl
  have hS : ∀ i : Fin 4, (Equiv.symm (Subtype.val S) i).val =
      ![(0, 0), (0, 1), (1, 0), (1, 1)] i := fun _ => rfl
  have hR : ∀ i : Fin 4, (Equiv.symm (Subtype.val R) i).val =
      ![(0, 0), (0, 1), (0, 2), (1, 0)] i := fun _ => rfl
  have hTS : Covers 4 tShape sShape := SeminormalFailure.cover_of_prefix _ _
    SeminormalFailure.coverTS
  have hSR : Covers 4 sShape rShape := SeminormalFailure.cover_of_prefix _ _
    SeminormalFailure.coverSR
  let g : Equiv.Perm (Fin 4) →* H 3 := DegenerateAffineHeckeAlgebra.permutation Complex 4
  have hg (i : Fin 3) : g (adjacent 3 i) = reflection 3 i :=
    DegenerateAffineHeckeAlgebra.permutation_adjacent Complex 4 i
  have hLift : FreeMonoid.lift (reflection 3) = g.comp (FreeMonoid.lift (adjacent 3)) := by
    apply FreeMonoid.hom_eq
    intro i
    exact (hg i).symm
  have hWord (w : Equiv.Perm (Fin 4)) : FreeMonoid.lift (reflection 3) (word 3 w) = g w := by
    have hw : ∃ u : FreeMonoid (Fin 3), FreeMonoid.lift (adjacent 3) u = w := by
      have hm : w ∈ MonoidHom.mrange (FreeMonoid.lift (adjacent 3)) := by
        rw [FreeMonoid.mrange_lift, Equiv.Perm.mclosure_swap_castSucc_succ]
        exact Submonoid.mem_top _
      exact hm
    have hChosen : FreeMonoid.lift (adjacent 3) (word 3 w) = w := Classical.choose_spec hw
    rw [hLift, MonoidHom.comp_apply, hChosen]
  let ι := MonoidAlgebra.lift Complex (H 3) (Equiv.Perm (Fin 4)) g
  have hProjector (d : Shape 4) (U : Std 4 d) :
      e 3 d U = ι (SeminormalTableauProjector 4 (by decide) d U) := by
    change Finsupp.sum (MonoidAlgebra.coeff (SeminormalTableauProjector 4 (by decide) d U))
      (fun w c => c • FreeMonoid.lift (reflection 3) (word 3 w)) = _
    simp only [ι, MonoidAlgebra.lift_apply, hWord]
  let poly : MvPolynomial (Fin 4) Complex →ₐ[Complex] H 3 :=
    DegenerateAffineHeckeAlgebra.polynomial Complex 4
  have hPoly (F : MvPolynomial (Fin 4) Complex) : poly F = eval 3 F :=
    SeminormalFailure.polynomial_apply 4 F
  have hX (j : Fin 4) : poly (MvPolynomial.X j) = dot 3 j :=
    DegenerateAffineHeckeAlgebra.polynomial_X Complex 4 j
  obtain ⟨⟨basis, hb⟩, dd, ρ, hdd, hdot, hreflection⟩ := CoinvariantModel
  let Z (j : Fin 4) : Module.End Complex CoinvariantModel.V :=
    LinearMap.mulLeft Complex (CoinvariantModel.q (MvPolynomial.X j))
  let A := Algebra.adjoin Complex (Set.range Z)
  have hImage (F : MvPolynomial (Fin 4) Complex) : ρ (eval 3 F) ∈ A := by
    rw [← hPoly]
    induction F using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
      exact A.algebraMap_mem c
    | add p r hp hr =>
      rw [map_add, map_add]
      exact A.add_mem hp hr
    | mul_X p j hp =>
      rw [map_mul, map_mul, hX, hdot j]
      exact A.mul_mem hp (A.neg_mem (Algebra.subset_adjoin (Set.mem_range_self j)))
  have certificate :=
    SeminormalSeparatingCertificate T S R hT hS hR g hg basis dd ρ hb hdd hdot hreflection
  obtain ⟨_, _, _, _, _, _, hNonzero, hVanish⟩ := certificate
  have hNe (F : MvPolynomial (Fin 4) Complex) :
      e 3 tShape T * dot 3 0 * e 3 sShape S * dot 3 0 * e 3 rShape R ≠
        e 3 tShape T * eval 3 F * e 3 rShape R := by
    intro h
    simp only [hProjector] at h
    have hρ := congrArg (fun x => ρ x) h
    have hz := hVanish (ρ (eval 3 F)) (hImage F)
    apply hNonzero
    rw [hρ]
    simpa only [map_mul] using hz
  constructor
  · intro collapses
    obtain ⟨F, hF⟩ := collapses 3 tShape sShape rShape hTS hSR T S R
      (MvPolynomial.X 0) (MvPolynomial.X 0)
    exact hNe F (by simpa only [← hPoly, hX] using hF)
  · exact ⟨T, S, R, hT, hS, hR, hTS, hSR, hNe⟩
