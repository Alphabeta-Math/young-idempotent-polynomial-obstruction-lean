import YoungImages

/- Full all-size MO469530 disproof in the declared normalized row-column
 convention. All complex polynomials F, with no degree bound, are covered
 by the cyclic-commutant certificate in an actual representation of the
 seven-relator source quotient. No Coxeter/PBW package is imported. -/
namespace CompatFinal
noncomputable section
open OMA.S_mo_469530 CompatTableaux

theorem not_Crc : ¬ Crc := by
  intro hC
  obtain ⟨perm, dot, hGen, collapses⟩ := hC 4 (by decide)
  have hTS : OMA.S_mo_469530.cover 4 shapeT shapeS := official_cover _ _ coverTS
  have hSR : OMA.S_mo_469530.cover 4 shapeS shapeR := official_cover _ _ coverSR
  obtain ⟨F, hF⟩ := collapses shapeT shapeS shapeR hTS hSR stdT stdS stdR
    (MvPolynomial.X 0) (MvPolynomial.X 0)
  obtain ⟨imT, imS, imR⟩ := CompatYoungImages.images perm hGen.1
  have mapped := congrArg CompatQuotientModel.representation hF
  simp only [map_mul, imT, imS, imR, hGen.2 0,
    CompatQuotientModel.representation_x] at mapped
  exact CompatMatrixObstruction.separates _
    (CompatQuotientModel.polynomial_mem dot hGen.2 F) mapped

end
end CompatFinal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469530.main) := CompatFinal.not_Crc
