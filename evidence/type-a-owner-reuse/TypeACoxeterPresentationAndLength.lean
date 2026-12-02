import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Normalization
import TauCeti.Algebra.TypeAHeckeAlgebra.Parabolic.PermutationModule
import OwnerReuse.ParabolicOrbitTableClassification

set_option maxHeartbeats 2000000

theorem TypeACoxeterPresentationAndLength : (
∀ (n : Nat), 2 ≤ n →
  let M := CoxeterMatrix.A (n - 1)
  let cs := CoxeterMatrix.toCoxeterSystem M
  let invCount := fun σ : Equiv.Perm (Fin n) =>
    Finset.card (Finset.filter
      (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1) Finset.univ)
  ∃ φ : CoxeterMatrix.Group M ≃* Equiv.Perm (Fin n),
    (∀ i : Fin (n - 1),
      φ (CoxeterSystem.simple cs i) =
        Equiv.swap (TauCeti.BraidGroup.strand i) (TauCeti.BraidGroup.strandSucc i)) ∧
    (∀ w : CoxeterMatrix.Group M, CoxeterSystem.length cs w = invCount (φ w)) ∧
    (∀ word : List (Fin (n - 1)), CoxeterSystem.IsReduced cs word ↔
      List.length word = invCount (φ (CoxeterSystem.wordProd cs word)))
) :=
(by
  intro n _
  let cs := (CoxeterMatrix.A (n - 1)).toCoxeterSystem
  let ps := TauCeti.permCoxeterSystem n
  -- Alphabeta Math step 1.2 constructs the adjacent-transposition isomorphism
  -- by generation and a cardinality bound. TauCeti supplies the same
  -- isomorphism via the exchange condition for the concrete adjacent
  -- transpositions. The supplier works for all n, including the required n ≥ 2.
  let φ := ps.mulEquiv.symm
  have hsimple (i : Fin (n - 1)) : φ (cs.simple i) = ps.simple i := by
    exact ps.mulEquiv_symm_simple i
  -- Step 1.2 transports minimum word length by matching the simple generators.
  -- Apply the transport lemma and compare the two systems on the permutation group.
  have hlength (w : (CoxeterMatrix.A (n - 1)).Group) :
      cs.length w =
        Finset.card (Finset.filter
          (fun p : Fin n × Fin n => p.1 < p.2 ∧ φ w p.2 < φ w p.1) Finset.univ) := by
    calc
      cs.length w = (cs.map φ).length (φ w) := (cs.length_map φ w).symm
      _ = ps.length (φ w) :=
        (cs.map φ).length_eq_of_simple_eq ps
          (fun i => (cs.map_simple φ i).trans (hsimple i)) (φ w)
      -- Step 1.2 compares length and inversions by adjacent swaps. The
      -- checked inversion formula uses induction on Coxeter length, removing
      -- a right descent to reduce both counts by one.
      _ = _ := TauCeti.permCoxeterSystem_length_eq_card_inversion (φ w)
  refine ⟨φ, ?_, hlength, ?_⟩
  · intro i
    exact (hsimple i).trans (TauCeti.permCoxeterSystem_simple i)
  · intro word
    -- The last claim of step 1.2 follows from the definition of a reduced word.
    change cs.length (cs.wordProd word) = word.length ↔ _
    rw [hlength]
    exact eq_comm)
