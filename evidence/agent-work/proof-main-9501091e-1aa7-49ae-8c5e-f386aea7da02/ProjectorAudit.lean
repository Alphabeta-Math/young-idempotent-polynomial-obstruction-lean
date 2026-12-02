import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Proofs.StandardYoungTableau

set_option maxHeartbeats 2000000

-- Alphabeta Math, thm-primitive-tableau-idempotents-by-jucys-murphy-interpolation,
-- Statement, lines 39–42 at 363e86f797eea4a7200d9ba311d75b4099d494e4.
-- The recursion follows steps 1.1 and 1.3 and realizes the manuscript's (4).
-- For n = 1 the value is 1. Fin n uses label k - 1 for source label k.
-- The inverse tableau labeling on Fin.castSucc enumerates the prefix cells.
-- Standardness makes each prefix a Young diagram: membership forces all
-- cells to its left and above to have smaller labels. An addable cell is
-- the origin or the successor of a prefix cell to its right or below, lies
-- outside the prefix, and has its left and upper neighbors when required.
-- After removing the last cell's content, each remaining c differs from
-- that content, so the denominator is nonzero in ℂ as in step 1.3.
-- The previously computed projector is included via the permutation
-- embedding fixing the newest label and its induced ℂ-algebra homomorphism.
-- Finset.sort gives a fixed order for the product of affine polynomials in
-- a single Jucys–Murphy element. The endpoint is the recursive formula.
--
-- MO469530, “Some further observations”: the symmetric-ideal inference
-- fails. In the three-strand chain the row-column sandwich e_column x₁ e_hook
-- has leading identity coefficient (x₁ - 2*x₂ + x₃)/18, which stays nonzero
-- when multiplied by x₁ + x₂ + x₃ by PBW. The displayed two-dot examples
-- do vanish on both sides by the degree-three sign/trivial bound.
-- Lascoux, arXiv:1011.5815v1, p. 1, includes diagonal zero factors in the
-- Vandermonde display. Its intended range is i < j. These source corrections
-- are recorded in docs/literature-errors.md and do not enter the recursion.


noncomputable def SeminormalTableauProjector : (
∀ (n : Nat), 0 < n →
  ∀ (shape : { μ : YoungDiagram // YoungDiagram.card μ = n }),
    { t : StandardYoungTableau.1 n shape // StandardYoungTableau.2.1 n shape t } →
      MonoidAlgebra Complex (Equiv.Perm (Fin n))
) :=
(let Cell := Nat × Nat
let GroupAlgebra := fun n : Nat => MonoidAlgebra Complex (Equiv.Perm (Fin n))
let content := fun cell : Cell => (Int.ofNat cell.2) - (Int.ofNat cell.1)
let addableContents := fun cells : Finset Cell =>
  let candidates :=
    insert (0, 0) (Finset.image (fun cell : Cell => (cell.1, Nat.succ cell.2)) cells ∪
      Finset.image (fun cell : Cell => (Nat.succ cell.1, cell.2)) cells)
  Finset.image content (Finset.filter (fun cell : Cell =>
    cell ∉ cells ∧
      (cell.1 = 0 ∨ (cell.1 - 1, cell.2) ∈ cells) ∧
      (cell.2 = 0 ∨ (cell.1, cell.2 - 1) ∈ cells)) candidates)
let projector : (k : Nat) → (Fin (k + 1) → Cell) → GroupAlgebra (k + 1) :=
  Nat.rec (motive := fun k => (Fin (k + 1) → Cell) → GroupAlgebra (k + 1))
    (fun _ => 1)
    (fun k previous cellAt =>
      let prefixCellAt := fun i : Fin (k + 1) => cellAt (Fin.castSucc i)
      let prefixShape := Finset.image prefixCellAt Finset.univ
      let lastLabel := Fin.last (k + 1)
      let lastContent := content (cellAt lastLabel)
      let otherContents := Finset.filter (fun c => c ≠ lastContent) (addableContents prefixShape)
      let jucysMurphy : GroupAlgebra (k + 2) :=
        Finset.sum Finset.univ (fun i : Fin (k + 1) =>
          MonoidAlgebra.single (Equiv.swap (Fin.castSucc i) lastLabel) (1 : Complex))
      let factor := fun c : Int =>
        ((Int.cast (lastContent - c) : Complex)⁻¹) •
          (jucysMurphy - algebraMap Complex (GroupAlgebra (k + 2)) (Int.cast c))
      let embed := Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := k + 1))
      MonoidAlgebra.mapDomainAlgHom Complex Complex embed (previous prefixCellAt) *
        List.prod (List.map factor (Finset.sort otherContents (fun a b => a ≤ b))))
fun n =>
  match n with
  | 0 => fun positive => False.elim (Nat.lt_irrefl 0 positive)
  | Nat.succ k => fun _ _ t =>
      projector k (fun i => Subtype.val (Equiv.symm (Subtype.val t) i)))

example (shape : { μ : YoungDiagram // YoungDiagram.card μ = 1 })
    (t : { t : StandardYoungTableau.1 1 shape // StandardYoungTableau.2.1 1 shape t }) :
    SeminormalTableauProjector 1 (Nat.zero_lt_succ 0) shape t = 1 := rfl

example (k : Nat) (w : Equiv.Perm (Fin (k + 1))) :
    Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := k + 1)) w (Fin.last (k + 1)) =
      Fin.last (k + 1) := by
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  apply Equiv.Perm.viaEmbedding_apply_of_notMem
  rintro ⟨i, hi⟩
  have h := congrArg Fin.val hi
  change i.val = k + 1 at h
  exact (Nat.ne_of_lt i.isLt) h

#print axioms SeminormalTableauProjector
