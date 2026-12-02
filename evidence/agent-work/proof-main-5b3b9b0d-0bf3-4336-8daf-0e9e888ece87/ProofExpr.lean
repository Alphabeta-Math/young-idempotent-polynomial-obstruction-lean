by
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
    exact htarget (t * CentreCollapse.dot n P * s * CentreCollapse.dot n Q * r)
