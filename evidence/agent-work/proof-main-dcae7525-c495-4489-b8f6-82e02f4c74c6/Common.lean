import Proofs.DegenerateAffineHeckePBW
import Proofs.TableauRowColumnStabilizers
import Proofs.DominanceOnPartitions
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.NormNum

namespace SymIdealProof

open DegenerateAffineHeckeAlgebra HeckePBW BigOperators
open scoped Matrix
attribute [local instance] HeckePBW.fractionAction HeckePBW.fractionScalarCommutes

noncomputable section

abbrev H := Quotient Complex
abbrev Poly := HeckePBW.P Complex
abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
abbrev Shape (n : Nat) := {d : YoungDiagram // d.card = n}
abbrev Tab (n : Nat) (d : Shape n) := StandardYoungTableau.1 n d
abbrev D := polynomial Complex
abbrev G := permutation Complex
abbrev B := basis Complex

def cellAt {n : Nat} {d : Shape n} (T : Tab n d) (i : Fin n) : Nat × Nat := (T.symm i).1

def rows {n : Nat} {d : Shape n} (T : Tab n d) : Subgroup (Perm n) :=
  (TableauRowColumnStabilizers n d T).2.2.1

def cols {n : Nat} {d : Shape n} (T : Tab n d) : Subgroup (Perm n) :=
  (TableauRowColumnStabilizers n d T).2.2.2.1

theorem mem_rows {n : Nat} {d : Shape n} (T : Tab n d) (w : Perm n) :
    w ∈ rows T ↔ ∀ i, (cellAt T (w i)).1 = (cellAt T i).1 := by
  change (∀ i, (_ : Fin _) = _) ↔ _
  exact forall_congr' fun _ => Fin.ext_iff

theorem mem_cols {n : Nat} {d : Shape n} (T : Tab n d) (w : Perm n) :
    w ∈ cols T ↔ ∀ i, (cellAt T (w i)).2 = (cellAt T i).2 := by
  change (∀ i, (_ : Fin _) = _) ↔ _
  exact forall_congr' fun _ => Fin.ext_iff

def perms {n : Nat} (S : Subgroup (Perm n)) : Finset (Perm n) :=
  @Finset.filter (Perm n) (fun w => w ∈ S) (Classical.decPred _) Finset.univ

@[simp] theorem mem_perms {n : Nat} (S : Subgroup (Perm n)) (w : Perm n) :
    w ∈ perms S ↔ w ∈ S := by simp [perms]

def sign {n : Nat} (w : Perm n) : Complex := ((Equiv.Perm.sign w : Int) : Complex)

theorem sign_mul {n : Nat} (u v : Perm n) : sign (u * v) = sign u * sign v := by
  simp [sign]

theorem sign_swap {n : Nat} {i j : Fin n} (h : i ≠ j) : sign (Equiv.swap i j) = -1 := by
  simp [sign, Equiv.Perm.sign_swap h]

def hookProduct {n : Nat} (shape : Shape n) : Nat :=
  shape.val.cells.prod (fun c =>
    1 + (shape.val.rowLen c.1 - (c.2 + 1)) + (shape.val.colLen c.2 - (c.1 + 1)))

def rowSum {n : Nat} {A : Type*} [Semiring A] (g : Perm n →* A)
    (S : Subgroup (Perm n)) : A := ∑ w ∈ perms S, g w

def colSum {n : Nat} {A : Type*} [Ring A] [Algebra Complex A] (g : Perm n →* A)
    (S : Subgroup (Perm n)) : A := ∑ w ∈ perms S, sign w • g w

def rc {n : Nat} {d : Shape n} (T : Tab n d) : H n :=
  ((hookProduct d : Complex)⁻¹) • (rowSum (G n) (rows T) * colSum (G n) (cols T))

def rowPrefix {n : Nat} (d : Shape n) (k : Nat) := ∑ i ∈ Finset.range k, d.val.rowLen i

def strict {n : Nat} (a b : Shape n) := a ≠ b ∧ ∀ k, rowPrefix a k ≤ rowPrefix b k

def cover {n : Nat} (a b : Shape n) := strict a b ∧ ¬ ∃ c, strict a c ∧ strict c b

-- The already checked PBW proof realizes the presented algebra in the rational
-- crossed product. This gives centrality directly from permutation invariance,
-- without a separate theorem on generators of the symmetric subalgebra.
theorem model_injective (n : Nat) : Function.Injective (model Complex n) := by
  classical
  let b := Pi.basis (fun _ : Perm n => MvPolynomial.basisMonomials (Fin n) Complex)
  let F : (Perm n → Poly n) →ₗ[Complex] H n :=
    b.constr Complex (fun p => family Complex n (Finsupp.equivFunOnFinite p.2, p.1))
  have hF : Function.Surjective F := by
    rw [← LinearMap.range_eq_top, ← span_family Complex n]
    apply le_antisymm (by rw [span_family]; exact le_top)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, w⟩, rfl⟩
    refine ⟨b ⟨w, Finsupp.equivFunOnFinite.symm a⟩, ?_⟩
    simp [F, Module.Basis.constr_basis]
  have hcomp : (model Complex n).toLinearMap.comp F = modelCombination Complex n := by
    apply b.ext
    rintro ⟨w, a⟩
    simp only [LinearMap.comp_apply, F, Module.Basis.constr_basis, family,
      AlgHom.toLinearMap_apply, map_mul]
    have hp := polynomial_monomial Complex n a
    change D n (MvPolynomial.monomial a 1) = ordered Complex n (Finsupp.equivFunOnFinite a) at hp
    rw [← hp]
    change (model Complex n).comp (D n) (MvPolynomial.monomial a 1) * _ = _
    rw [model_polynomial]
    simp only [b, Pi.basis_apply, modelCombination_single, imagePerm]
    rfl
  have hm : Function.Injective ((model Complex n).toLinearMap.comp F) :=
    hcomp ▸ modelCombination_injective Complex n
  intro a b hab
  obtain ⟨a', rfl⟩ := hF a
  obtain ⟨b', rfl⟩ := hF b
  exact congrArg F (hm hab)

theorem symmetric_central {n : Nat} {f : Poly n} (hf : MvPolynomial.IsSymmetric f)
    (h : H n) : D n f * h = h * D n f := by
  apply model_injective n
  simp only [map_mul]
  have he := DFunLike.congr_fun (model_polynomial Complex n) f
  change model Complex n (D n f) = includePoly Complex n f at he
  rw [he]
  clear he
  generalize model Complex n h = z
  induction z using SkewMonoidAlgebra.induction_on' with
  | single w a =>
    change SkewMonoidAlgebra.single 1 (algebraMap _ _ f) * SkewMonoidAlgebra.single w a =
      SkewMonoidAlgebra.single w a * SkewMonoidAlgebra.single 1 (algebraMap _ _ f)
    rw [SkewMonoidAlgebra.single_mul_single, SkewMonoidAlgebra.single_mul_single,
      one_mul, mul_one, one_smul, smul_def, permute_poly, hf w, mul_comm]
  | add a b ha hb => rw [mul_add, add_mul, ha, hb]

end
end SymIdealProof
