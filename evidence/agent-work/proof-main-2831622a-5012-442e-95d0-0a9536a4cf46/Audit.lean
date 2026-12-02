import DegenerateAffineHeckeChecked

namespace HeckePresentationAudit

open DegenerateAffineHeckeAlgebra

example (d : Nat) :
    (DegenerateAffineHeckeAlgebra.{0} d).1 = ideal Complex d := rfl

example (d : Nat) :
    (DegenerateAffineHeckeAlgebra.{0} d).2.1 = quotientMap Complex d := rfl

example (d : Nat) (i : Fin (d - 1)) :
    let D := DegenerateAffineHeckeAlgebra.{0} d
    let s := D.2.1 (FreeAlgebra.ι Complex (Sum.inr i))
    let x : Fin d → _ := fun j => D.2.1 (FreeAlgebra.ι Complex (Sum.inl j))
    s * x (hi i) - x (lo i) * s = 1 ∧ x (hi i) * s - s * x (lo i) = 1 :=
  ⟨reflection_dot_hi Complex i, dot_hi_reflection Complex i⟩

example (d : Nat) (i : Fin d) :
    polynomial Complex d (MvPolynomial.X i) =
      (DegenerateAffineHeckeAlgebra.{0} d).2.1 (FreeAlgebra.ι Complex (Sum.inl i)) :=
  polynomial_X Complex d i

example (d : Nat) (i : Fin (d - 1)) :
    permutation Complex d
        (Equiv.swap
          (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩ : Fin d)
          (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin d)) =
      (DegenerateAffineHeckeAlgebra.{0} d).2.1 (FreeAlgebra.ι Complex (Sum.inr i)) :=
  permutation_adjacent Complex d i

end HeckePresentationAudit

#print axioms DegenerateAffineHeckeAlgebra
#print axioms DegenerateAffineHeckeAlgebra.quotientMap_relator
#print axioms DegenerateAffineHeckeAlgebra.dot_commute
#print axioms DegenerateAffineHeckeAlgebra.reflection_sq
#print axioms DegenerateAffineHeckeAlgebra.reflection_braid
#print axioms DegenerateAffineHeckeAlgebra.reflection_far_commute
#print axioms DegenerateAffineHeckeAlgebra.reflection_dot_commute
#print axioms DegenerateAffineHeckeAlgebra.reflection_dot_hi
#print axioms DegenerateAffineHeckeAlgebra.dot_hi_reflection
#print axioms DegenerateAffineHeckeAlgebra.adjoin_quotient_generators
#print axioms DegenerateAffineHeckeAlgebra.polynomial_X
#print axioms DegenerateAffineHeckeAlgebra.permutation_adjacent
#print axioms DegenerateAffineHeckeAlgebra.groupAlgebra_single
