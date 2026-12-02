import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.NormNum
import Proofs.DegenerateAffineHeckePBW
import Proofs.TableauRowColumnStabilizers
import Proofs.DominanceOnPartitions

set_option maxHeartbeats 2000000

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
namespace SymIdealProof

open BigOperators
open scoped Matrix
noncomputable section

def firstRows (d : YoungDiagram) (k : Nat) : Finset (Nat × Nat) :=
  d.cells.filter (fun c => c.1 < k)

theorem card_firstRows {n : Nat} (d : Shape n) (k : Nat) :
    (firstRows d.val k).card = rowPrefix d k := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range k)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [YoungDiagram.rowLen_eq_card]
    congr 1
    ext c
    simp only [firstRows, Finset.mem_filter, YoungDiagram.mem_row_iff, YoungDiagram.mem_cells]
    have hik := Finset.mem_range.mp hi
    constructor
    · rintro ⟨⟨hc, _⟩, rfl⟩
      exact ⟨hc, rfl⟩
    · rintro ⟨hc, rfl⟩
      exact ⟨⟨hc, hik⟩, rfl⟩
  · intro c hc
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hc).2

theorem firstRows_col_card (d : YoungDiagram) (k j : Nat) :
    ((firstRows d k).filter (fun c => c.2 = j)).card = min k (d.colLen j) := by
  have he : (firstRows d k).filter (fun c => c.2 = j) =
      (Finset.range (min k (d.colLen j))) ×ˢ {j} := by
    ext c
    rcases c with ⟨i, j'⟩
    simp only [firstRows, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_singleton, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨⟨hc, hi⟩, rfl⟩
      exact ⟨lt_min hi (YoungDiagram.mem_iff_lt_colLen.mp hc), rfl⟩
    · rintro ⟨hi, rfl⟩
      exact ⟨⟨YoungDiagram.mem_iff_lt_colLen.mpr ((lt_min_iff.mp hi).2),
        (lt_min_iff.mp hi).1⟩, rfl⟩
  rw [he, Finset.card_product]
  simp

theorem cell_mem {n : Nat} {d : Shape n} (T : Tab n d) (a : Fin n) : cellAt T a ∈ d.val :=
  (YoungDiagram.mem_cells _).1 (T.symm a).2

theorem cell_inj {n : Nat} {d : Shape n} (T : Tab n d) : Function.Injective (cellAt T) :=
  fun _ _ h => T.symm.injective (Subtype.ext h)

-- A column can meet at most k of the selected rows, and can contain
-- at most its own number of cells. Summing these capacities is precisely
-- the size of the first k rows of the column tableau's diagram.
theorem row_column_collision {n : Nat} {d e : Shape n} (T : Tab n d) (S : Tab n e)
    (w : Perm n) (k : Nat) (h : rowPrefix d k < rowPrefix e k) :
    ∃ a b : Fin n, a ≠ b ∧
      (cellAt T a).2 = (cellAt T b).2 ∧
      (cellAt S (w⁻¹ a)).1 = (cellAt S (w⁻¹ b)).1 := by
  classical
  by_contra! hn
  let rowOf := fun a : Fin n => (cellAt S (w⁻¹ a)).1
  let colOf := fun a : Fin n => (cellAt T a).2
  let U : Finset (Fin n) := Finset.univ.filter (fun a => rowOf a < k)
  let J := Finset.range (d.val.rowLen 0)
  have hU : U.card = rowPrefix e k := by
    rw [← card_firstRows]
    apply Finset.card_nbij (fun a => cellAt S (w⁻¹ a))
    · intro a ha
      exact Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).2 (cell_mem S _),
        (Finset.mem_filter.mp ha).2⟩
    · intro a _ b _ hab
      exact (w⁻¹).injective (cell_inj S hab)
    · intro c hc
      have hmem := (Finset.mem_filter.mp hc).1
      let E : {a : Nat × Nat // a ∈ e.val.cells} ≃ Fin n := S
      refine ⟨w (E ⟨c, hmem⟩), ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change (E.symm (w.symm (w (E ⟨c, hmem⟩)))).val.1 < k
        rw [w.symm_apply_apply, E.symm_apply_apply]
        exact (Finset.mem_filter.mp hc).2
      · change (E.symm (w.symm (w (E ⟨c, hmem⟩)))).val = c
        rw [w.symm_apply_apply, E.symm_apply_apply]
  have hmU : ∀ a ∈ U, colOf a ∈ J := by
    intro a _
    apply Finset.mem_range.mpr
    have hm := YoungDiagram.up_left_mem d.val (Nat.zero_le (cellAt T a).1) le_rfl
      (cell_mem T a)
    exact YoungDiagram.mem_iff_lt_rowLen.mp hm
  have hmD : ∀ c ∈ firstRows d.val k, c.2 ∈ J := by
    intro c hc
    apply Finset.mem_range.mpr
    exact YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.up_left_mem d.val
      (Nat.zero_le c.1) le_rfl ((YoungDiagram.mem_cells _).1 (Finset.mem_filter.mp hc).1))
  have hcard (j : Nat) : (U.filter (fun a => colOf a = j)).card ≤ min k (d.val.colLen j) := by
    apply le_min
    · rw [← Finset.card_range k]
      apply Finset.card_le_card_of_injOn rowOf
      · intro a ha
        exact Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
      · intro a ha b hb hab
        by_contra hne
        exact hn a b hne ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm) hab
    · rw [← Finset.card_range (d.val.colLen j)]
      apply Finset.card_le_card_of_injOn (fun a => (cellAt T a).1)
      · intro a ha
        apply Finset.mem_range.mpr
        have ht := YoungDiagram.mem_iff_lt_colLen.mp (cell_mem T a)
        exact (Finset.mem_filter.mp ha).2 ▸ ht
      · intro a ha b hb hab
        exact cell_inj T (Prod.ext hab ((Finset.mem_filter.mp ha).2.trans
          (Finset.mem_filter.mp hb).2.symm))
  have hle : U.card ≤ (firstRows d.val k).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmU, Finset.card_eq_sum_card_fiberwise hmD]
    apply Finset.sum_le_sum
    intro j _
    rw [firstRows_col_card]
    exact hcard j
  rw [hU, card_firstRows] at hle
  omega

theorem rowSum_translate {n : Nat} {A : Type*} [Semiring A]
    (g : Perm n →* A) (S : Subgroup (Perm n)) (u : Perm n) (hu : u ∈ S) :
    g u * rowSum g S = rowSum g S := by
  classical
  rw [rowSum, Finset.mul_sum]
  apply Finset.sum_equiv (Equiv.mulLeft u)
  · intro v
    simp only [mem_perms, Equiv.coe_mulLeft]
    exact ⟨S.mul_mem hu, fun h => by simpa using S.mul_mem (S.inv_mem hu) h⟩
  · intro v _
    exact (map_mul g u v).symm

theorem colSum_translate {n : Nat} {A : Type*} [Ring A] [Algebra Complex A]
    (g : Perm n →* A) (S : Subgroup (Perm n)) (u : Perm n) (hu : u ∈ S)
    (hs : sign u = -1) :
    colSum g S * g u = -colSum g S := by
  classical
  rw [colSum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  apply Finset.sum_equiv (Equiv.mulRight u)
  · intro v
    simp only [mem_perms, Equiv.coe_mulRight]
    exact ⟨fun h => S.mul_mem h hu, fun h => by simpa using S.mul_mem h (S.inv_mem hu)⟩
  · intro v _
    simp [Equiv.coe_mulRight, sign_mul, hs, map_mul]

theorem col_group_row_zero {n : Nat} {A : Type*} [Ring A] [Algebra Complex A]
    (g : Perm n →* A) {d e : Shape n} (T : Tab n d) (S : Tab n e)
    (w : Perm n) (k : Nat) (h : rowPrefix d k < rowPrefix e k) :
    colSum g (cols T) * g w * rowSum g (rows S) = 0 := by
  obtain ⟨a, b, hab, hc, hr⟩ := row_column_collision T S w k h
  let u := Equiv.swap a b
  let v := Equiv.swap (w⁻¹ a) (w⁻¹ b)
  have hu : u ∈ cols T := (mem_cols T u).2 (Equiv.apply_swap_eq_self (v := fun i => (cellAt T i).2) hc)
  have hv : v ∈ rows S := (mem_rows S v).2 (Equiv.apply_swap_eq_self (v := fun i => (cellAt S i).1) hr)
  have he : u * w = w * v := by
    apply Equiv.ext
    intro i
    change u (w i) = w (v i)
    have hi := w.injective.swap_apply (w⁻¹ a) (w⁻¹ b) i
    change Equiv.swap (w (w.symm a)) (w (w.symm b)) (w i) = w (v i) at hi
    simpa only [Equiv.apply_symm_apply, u] using hi
  let C := colSum g (cols T)
  let R := rowSum g (rows S)
  have hg : g u * g w = g w * g v := by rw [← map_mul, ← map_mul, he]
  have hneg : -(C * g w * R) = C * g w * R := calc
    -(C * g w * R) = (C * g u) * g w * R := by
      rw [colSum_translate g (cols T) u hu (sign_swap hab), neg_mul, neg_mul]
    _ = C * g w * R := by
      rw [mul_assoc C, hg, mul_assoc C, mul_assoc (g w), rowSum_translate g (rows S) v hv, mul_assoc]
  have hadd : (C * g w * R) + (C * g w * R) = 0 := by
    calc
      _ = -(C * g w * R) + (C * g w * R) := congrArg (fun x => x + _) hneg.symm
      _ = 0 := neg_add_cancel _
  have htwo : (2 : Complex) • (C * g w * R) = 0 := by
    rw [two_smul, hadd]
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

abbrev GA (n : Nat) := MonoidAlgebra Complex (Perm n)

def unitGroup (n : Nat) : Perm n →* GA n := MonoidAlgebra.of Complex (Perm n)

def young {n : Nat} {d : Shape n} (T : Tab n d) : GA n :=
  rowSum (unitGroup n) (rows T) * colSum (unitGroup n) (cols T)

theorem young_middle_zero {n : Nat} {d e : Shape n} (T : Tab n d) (S : Tab n e)
    (k : Nat) (hk : rowPrefix d k < rowPrefix e k) (x : GA n) :
    young T * x * young S = 0 := by
  induction x using MonoidAlgebra.induction_on with
  | of w =>
    change young T * unitGroup n w * young S = 0
    simp only [young]
    have he :
      (rowSum (unitGroup n) (rows T) * colSum (unitGroup n) (cols T)) * unitGroup n w *
        (rowSum (unitGroup n) (rows S) * colSum (unitGroup n) (cols S)) =
      rowSum (unitGroup n) (rows T) *
        (colSum (unitGroup n) (cols T) * unitGroup n w * rowSum (unitGroup n) (rows S)) *
        colSum (unitGroup n) (cols S) := by simp only [mul_assoc]
    rw [he, col_group_row_zero (unitGroup n) T S w k hk, mul_zero, zero_mul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy, add_zero]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx, smul_zero]

def regularGroup (n : Nat) : Perm n →* Matrix (Perm n) (Perm n) Complex :=
  (Matrix.permMatrixHom (R := Complex)).comp
    { toFun := Equiv.mulLeft
      map_one' := Equiv.mulLeft_one
      map_mul' := Equiv.mulLeft_mul }

def regular (n : Nat) : GA n →ₐ[Complex] Matrix (Perm n) (Perm n) Complex :=
  MonoidAlgebra.lift Complex _ _ (regularGroup n)

theorem regular_coeff {n : Nat} (x : GA n) (w : Perm n) : regular n x w 1 = x.coeff w := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of p =>
    rw [MonoidAlgebra.of_apply, regular, MonoidAlgebra.lift_single, one_smul,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    change (Equiv.mulLeft p⁻¹).toPEquiv.toMatrix w 1 = _
    rw [PEquiv.toMatrix_apply]
    simp [Equiv.coe_mulLeft, inv_mul_eq_iff_eq_mul, eq_comm]
  | add x y hx hy => simp [hx, hy, MonoidAlgebra.coeff_add]
  | smul c x hx => simp [hx, MonoidAlgebra.coeff_smul]

theorem regular_injective (n : Nat) : Function.Injective (regular n) := by
  intro a b h
  ext w
  rw [← regular_coeff a, ← regular_coeff b, h]

open scoped ComplexOrder in
-- The faithful regular matrices give the same positivity argument as
-- the identity coefficient of the group-algebra product z† z.
theorem reverse_young_zero {n : Nat} {d e : Shape n} (T : Tab n d) (S : Tab n e)
    (h : ∀ x : GA n, young S * x * young T = 0) : young T * young S = 0 := by
  let z := young T * young S
  let rz := regular n z
  have htranspose (x : GA n) : ∃ y : GA n, regular n y = (regular n x)ᴴ := by
    induction x using MonoidAlgebra.induction_on with
    | of w =>
      refine ⟨MonoidAlgebra.of Complex (Perm n) w⁻¹, ?_⟩
      simp only [MonoidAlgebra.of_apply, regular, MonoidAlgebra.lift_single, one_smul]
      change (Equiv.mulLeft w).permMatrix Complex =
        ((Equiv.mulLeft w⁻¹).permMatrix Complex)ᴴ
      rw [Matrix.conjTranspose_permMatrix]
      rfl
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, map_add, Matrix.conjTranspose_add, ha, hb]⟩
    | smul c x hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨star c • a, by rw [map_smul, map_smul, Matrix.conjTranspose_smul, ha]⟩
  obtain ⟨u, hu⟩ := htranspose z
  have hzu : z * u * z = 0 := by
    change (young T * young S) * u * (young T * young S) = 0
    rw [← mul_assoc _ (young T) (young S), mul_assoc (young T) (young S) u,
      mul_assoc (young T) _ (young T), h u, mul_zero, zero_mul]
  have hrz : (rz * rzᴴ) * rz = 0 := by
    simpa only [map_mul, map_zero, hu] using congrArg (regular n) hzu
  have hh : rzᴴ * rz = 0 := (Matrix.self_mul_conjTranspose_mul_eq_zero rz rz).mp hrz
  apply regular_injective n
  rw [map_zero]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp hh

theorem distinct_rc_zero {n : Nat} {d e : Shape n} (T : Tab n d) (S : Tab n e)
    (hne : d ≠ e) : rc T * rc S = 0 := by
  let po := (DominanceOnPartitions n).1
  have hpo := (DominanceOnPartitions n).2.2.1
  have hlt : (∃ k, rowPrefix d k < rowPrefix e k) ∨
      (∃ k, rowPrefix e k < rowPrefix d k) := by
    by_contra! hn
    exact hne (po.le_antisymm _ _ ((hpo e d).2 fun k _ => hn.2 k)
      ((hpo d e).2 fun k _ => hn.1 k))
  have hz : young T * young S = 0 := by
    rcases hlt with ⟨k, hk⟩ | ⟨k, hk⟩
    · simpa using young_middle_zero T S k hk 1
    · exact reverse_young_zero T S (young_middle_zero S T k hk)
  have hmap {q : Shape n} (U : Tab n q) :
      (DegenerateAffineHeckeAlgebra.groupAlgebra Complex n) (young U) =
        rowSum (G n) (rows U) * colSum (G n) (cols U) := by
    simp [young, rowSum, colSum, unitGroup, MonoidAlgebra.of_apply]
  unfold rc
  rw [← hmap T, ← hmap S, smul_mul_assoc, mul_smul_comm, ← map_mul, hz, map_zero,
    smul_zero, smul_zero]

end
end SymIdealProof
namespace SymIdealProof

open BigOperators
noncomputable section

def column : Shape 3 := ⟨YoungDiagram.ofRowLens [1, 1, 1] (by decide), by decide⟩
def hook : Shape 3 := ⟨YoungDiagram.ofRowLens [2, 1] (by decide), by decide⟩
def row : Shape 3 := ⟨YoungDiagram.ofRowLens [3] (by decide), by decide⟩

def columnCells : Fin 3 → Nat × Nat := ![(0, 0), (1, 0), (2, 0)]
def hookCells : Fin 3 → Nat × Nat := ![(0, 0), (0, 1), (1, 0)]
def rowCells : Fin 3 → Nat × Nat := ![(0, 0), (0, 1), (0, 2)]

def mkTableau (d : Shape 3) (cells : Fin 3 → Nat × Nat)
    (hm : ∀ i, cells i ∈ d.val.cells) (hi : Function.Injective cells) : Tab 3 d :=
  (Equiv.ofBijective (fun i => (⟨cells i, hm i⟩ : {c // c ∈ d.val.cells}))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h => hi (congrArg Subtype.val h), by
        rw [Fintype.card_fin, Fintype.card_coe]
        exact d.2.symm⟩)).symm

theorem mkTableau_cellAt (d : Shape 3) (cells : Fin 3 → Nat × Nat)
    (hm : ∀ i, cells i ∈ d.val.cells) (hi : Function.Injective cells) :
    cellAt (mkTableau d cells hm hi) = cells := rfl

theorem standard_of_cellAt {d : Shape 3} {T : Tab 3 d} {cells : Fin 3 → Nat × Nat}
    (h : cellAt T = cells)
    (hr : ∀ a b : Fin 3, (cells a).1 = (cells b).1 → (cells a).2 + 1 = (cells b).2 → a < b)
    (hc : ∀ a b : Fin 3, (cells a).2 = (cells b).2 → (cells a).1 + 1 = (cells b).1 → a < b) :
    StandardYoungTableau.2.1 3 d T := by
  let E : {c // c ∈ d.val.cells} ≃ Fin 3 := T
  have he (c : {c // c ∈ d.val.cells}) : cells (E c) = c.val := by
    rw [← h]
    change (E.symm (E c)).val = c.val
    rw [E.symm_apply_apply]
  constructor
  · intro i j h1 h2
    exact hr (E ⟨(i, j), h1⟩) (E ⟨(i, j + 1), h2⟩)
      (by rw [he, he]) (by rw [he, he])
  · intro i j h1 h2
    exact hc (E ⟨(i, j), h1⟩) (E ⟨(i + 1, j), h2⟩)
      (by rw [he, he]) (by rw [he, he])

def columnT : Tab 3 column :=
  mkTableau column columnCells (by decide) (by
    exact (show ∀ i j : Fin 3, columnCells i = columnCells j → i = j by decide))

def hookT : Tab 3 hook :=
  mkTableau hook hookCells (by decide) (by
    exact (show ∀ i j : Fin 3, hookCells i = hookCells j → i = j by decide))

def rowT : Tab 3 row :=
  mkTableau row rowCells (by decide) (by
    exact (show ∀ i j : Fin 3, rowCells i = rowCells j → i = j by decide))

theorem column_standard : StandardYoungTableau.2.1 3 column columnT :=
  standard_of_cellAt (show cellAt columnT = columnCells from rfl) (by decide) (by decide)

theorem hook_standard : StandardYoungTableau.2.1 3 hook hookT :=
  standard_of_cellAt (show cellAt hookT = hookCells from rfl) (by decide) (by decide)

theorem row_standard : StandardYoungTableau.2.1 3 row rowT :=
  standard_of_cellAt (show cellAt rowT = rowCells from rfl) (by decide) (by decide)

@[simp] theorem column_rowLens : column.val.rowLens = [1, 1, 1] :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := by decide) (by decide)

@[simp] theorem hook_rowLens : hook.val.rowLens = [2, 1] :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := by decide) (by decide)

@[simp] theorem row_rowLens : row.val.rowLens = [3] :=
  YoungDiagram.rowLens_ofRowLens_eq_self (hw := by decide) (by decide)

theorem rowLen_getElem {n : Nat} (d : Shape n) (i : Nat) :
    d.val.rowLen i = d.val.rowLens[i]?.getD 0 := by
  by_cases hi : i < d.val.rowLens.length
  · rw [List.getElem?_eq_getElem hi]
    exact (YoungDiagram.get_rowLens (h := hi)).symm
  · rw [List.getElem?_eq_none (by omega)]
    exact (DominanceOnPartitions n).2.2.2.2.2.1 d i (by omega)

theorem column_ne_hook : column ≠ hook := by
  intro h
  have h' := congrArg (fun d : Shape 3 => d.val.rowLens) h
  simp at h'

theorem hook_ne_row : hook ≠ row := by
  intro h
  have h' := congrArg (fun d : Shape 3 => d.val.rowLens) h
  simp at h'

theorem shape3_cases (d : Shape 3) : d = column ∨ d = hook ∨ d = row := by
  have hs : d.val.rowLens.sum = 3 := d.val.sum_rowLens_eq_card.trans d.2
  have hp := d.val.pos_of_mem_rowLens
  have hd := d.val.rowLens_sorted
  have hl : d.val.rowLens = [1, 1, 1] ∨ d.val.rowLens = [2, 1] ∨ d.val.rowLens = [3] := by
    generalize d.val.rowLens = l at hs hp hd ⊢
    rcases l with _ | ⟨a, l⟩
    · simp at hs
    have ha := hp a (by simp)
    rcases l with _ | ⟨b, l⟩
    · simp at hs
      simp [hs]
    have hb := hp b (by simp)
    have hab : b ≤ a := hd (a := ⟨0, by simp⟩) (b := ⟨1, by simp⟩) (by exact Nat.zero_le 1)
    rcases l with _ | ⟨c, l⟩
    · simp at hs
      have h₁ : a = 2 := by omega
      have h₂ : b = 1 := by omega
      simp [h₁, h₂]
    have hc := hp c (by simp)
    rcases l with _ | ⟨z, l⟩
    · simp at hs
      have h₁ : a = 1 := by omega
      have h₂ : b = 1 := by omega
      have h₃ : c = 1 := by omega
      simp [h₁, h₂, h₃]
    have hz := hp z (by simp)
    simp only [List.sum_cons] at hs
    omega
  have hinj : Function.Injective YoungDiagram.rowLens :=
    fun x y h => YoungDiagram.equivListRowLens.injective (Subtype.ext h)
  rcases hl with h | h | h
  · exact Or.inl (Subtype.ext (hinj (h.trans column_rowLens.symm)))
  · exact Or.inr (Or.inl (Subtype.ext (hinj (h.trans hook_rowLens.symm))))
  · exact Or.inr (Or.inr (Subtype.ext (hinj (h.trans row_rowLens.symm))))

theorem prefix_saturates (d : Shape 3) (k : Nat) (hk : 3 ≤ k) : rowPrefix d k = 3 := by
  have hd : d.val.rowLens.length ≤ 3 := by
    rcases shape3_cases d with rfl | rfl | rfl <;> simp
  exact (DominanceOnPartitions 3).2.2.2.2.2.2 d k (hd.trans hk)

theorem column_hook_strict : strict column hook := by
  constructor
  · exact column_ne_hook
  · intro k
    by_cases hk : k < 3
    · have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases h with rfl | rfl | rfl <;> simp [rowPrefix, Finset.sum_range_succ, rowLen_getElem]
    · rw [prefix_saturates column k (by omega), prefix_saturates hook k (by omega)]

theorem hook_row_strict : strict hook row := by
  constructor
  · exact hook_ne_row
  · intro k
    by_cases hk : k < 3
    · have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases h with rfl | rfl | rfl <;> simp [rowPrefix, Finset.sum_range_succ, rowLen_getElem]
    · rw [prefix_saturates hook k (by omega), prefix_saturates row k (by omega)]

theorem column_hook_cover : cover column hook := by
  refine ⟨column_hook_strict, ?_⟩
  rintro ⟨d, h1, h2⟩
  rcases shape3_cases d with rfl | rfl | rfl
  · exact h1.1 rfl
  · exact h2.1 rfl
  · exact (show ¬ rowPrefix row 1 ≤ rowPrefix hook 1 by simp [rowPrefix, rowLen_getElem]) (h2.2 1)

theorem hook_row_cover : cover hook row := by
  refine ⟨hook_row_strict, ?_⟩
  rintro ⟨d, h1, h2⟩
  rcases shape3_cases d with rfl | rfl | rfl
  · exact (show ¬ rowPrefix hook 1 ≤ rowPrefix column 1 by simp [rowPrefix, rowLen_getElem]) (h1.2 1)
  · exact h1.1 rfl
  · exact h2.1 rfl

end
end SymIdealProof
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
namespace SymIdealProof

open DegenerateAffineHeckeAlgebra HeckePBW BigOperators
attribute [local instance] HeckePBW.fractionAction HeckePBW.fractionScalarCommutes
noncomputable section

theorem symmetricSum_symmetric : MvPolynomial.IsSymmetric symmetricSum := by
  have hf : MvPolynomial.psum (Fin 3) Complex 1 = symmetricSum := by
    simp [MvPolynomial.psum_one, Fin.sum_univ_three, symmetricSum, add_assoc]
  rw [← hf]
  exact MvPolynomial.psum_isSymmetric _ _ _

theorem lead_coeff_zero_index : lead.coeff (Finsupp.single (0 : Fin 3) 1) = (18 : Complex)⁻¹ := by
  have h10 : Finsupp.single (1 : Fin 3) (1 : Nat) ≠ Finsupp.single 0 1 := by
    intro h
    have h' := congrArg (fun a : Fin 3 →₀ Nat => a 0) h
    simpa [Finsupp.single_apply] using h'
  have h20 : Finsupp.single (2 : Fin 3) (1 : Nat) ≠ Finsupp.single 0 1 := by
    intro h
    have h' := congrArg (fun a : Fin 3 →₀ Nat => a 0) h
    simpa [Finsupp.single_apply] using h'
  rw [lead, two_mul]
  simp [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, h10, h20]

theorem lead_ne_zero : lead ≠ 0 := by
  intro h
  have hc := lead_coeff_zero_index
  rw [h, MvPolynomial.coeff_zero] at hc
  exact (inv_ne_zero (by norm_num : (18 : Complex) ≠ 0)) hc.symm

theorem symmetricSum_ne_zero : symmetricSum ≠ 0 := by
  have h10 : Finsupp.single (1 : Fin 3) (1 : Nat) ≠ Finsupp.single 0 1 := by
    intro h
    have h' := congrArg (fun a : Fin 3 →₀ Nat => a 0) h
    simpa [Finsupp.single_apply] using h'
  have h20 : Finsupp.single (2 : Fin 3) (1 : Nat) ≠ Finsupp.single 0 1 := by
    intro h
    have h' := congrArg (fun a : Fin 3 →₀ Nat => a 0) h
    simpa [Finsupp.single_apply] using h'
  intro h
  have hc := congrArg (fun p : Poly 3 => p.coeff (Finsupp.single 0 1)) h
  simp [symmetricSum, MvPolynomial.coeff_X, h10, h20] at hc

theorem corner_ne_zero : threeCorner ≠ 0 := by
  intro h
  have hc := corner_identity (a := Finsupp.single (0 : Fin 3) 1) (Finsupp.degree_single _ _)
  rw [h, map_zero, lead_coeff_zero_index] at hc
  exact (inv_ne_zero (by norm_num : (18 : Complex) ≠ 0)) hc.symm

theorem symmetricSum_mul_mem :
    symmetricSum * (MvPolynomial.X 0 : Poly 3) ∈
      Ideal.span {p : Poly 3 | MvPolynomial.IsSymmetric p ∧ MvPolynomial.constantCoeff p = 0} := by
  rw [mul_comm]
  apply Ideal.mul_mem_left
  apply Ideal.subset_span
  exact ⟨symmetricSum_symmetric, by simp [symmetricSum]⟩

-- The faithful PBW representation sends left multiplication by any
-- polynomial to coefficientwise multiplication by its image in the
-- fraction field. This proves the torsion-freeness needed in §4.
theorem dot_mul_ne_zero {n : Nat} {f : Poly n} {y : H n}
    (hf : f ≠ 0) (hy : y ≠ 0) : D n f * y ≠ 0 := by
  intro h
  have he := congrArg (model Complex n) h
  simp only [map_mul, map_zero] at he
  have hm := DFunLike.congr_fun (model_polynomial Complex n) f
  change model Complex n (D n f) = includePoly Complex n f at hm
  rw [hm] at he
  change SkewMonoidAlgebra.single 1 (algebraMap (Poly n) (L Complex n) f) *
    model Complex n y = 0 at he
  apply hy
  apply model_injective n
  rw [map_zero]
  ext w
  have hw := congrArg (fun x : HeckePBW.B Complex n => x.coeff w) he
  simp only [SkewMonoidAlgebra.coeff_single_one_mul, SkewMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hw
  have hi : algebraMap (Poly n) (L Complex n) f ≠ 0 :=
    fun h => hf ((IsFractionRing.injective (Poly n) (L Complex n)) (by simpa using h))
  simpa only [SkewMonoidAlgebra.coeff_zero, Finsupp.zero_apply] using
    (mul_eq_zero.mp hw).resolve_left hi

end
end SymIdealProof

theorem FailureOfSymmetricIdealReduction : (
let G := fun n : Nat => Sum (Fin n) (Fin (n - 1))
let presentation := _root_.DegenerateAffineHeckeAlgebra.{0}
let H := fun n : Nat => RingCon.Quotient (TwoSidedIdeal.ringCon (presentation n).1)
let x := fun (n : Nat) (i : Fin n) =>
  (presentation n).2.1 (FreeAlgebra.ι Complex (Sum.inl i : G n))
let s := fun (n : Nat) (i : Fin (n - 1)) =>
  (presentation n).2.1 (FreeAlgebra.ι Complex (Sum.inr i : G n))
let lo := fun (n : Nat) (i : Fin (n - 1)) =>
  (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
let hi := fun (n : Nat) (i : Fin (n - 1)) =>
  (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n)
let P := fun n : Nat => MvPolynomial (Fin n) Complex
let W := fun n : Nat => Equiv.Perm (Fin n)
let Shape := fun n : Nat => { μ : YoungDiagram // YoungDiagram.card μ = n }
let Tab := fun (n : Nat) (shape : Shape n) => _root_.StandardYoungTableau.1 n shape
let cellAt := fun (n : Nat) (shape : Shape n) (U : Tab n shape) (i : Fin n) =>
  Subtype.val (Equiv.symm U i)
let hookProduct := fun (n : Nat) (shape : Shape n) =>
  Finset.prod (YoungDiagram.cells shape.val) fun c =>
    1 + (YoungDiagram.rowLen shape.val c.1 - (c.2 + 1)) +
      (YoungDiagram.colLen shape.val c.2 - (c.1 + 1))
∃ (dot : (n : Nat) → AlgHom Complex (P n) (H n))
    (groupImage : (n : Nat) → MonoidHom (W n) (H n)),
  (∀ (n : Nat) (i : Fin n), dot n (MvPolynomial.X i) = x n i) ∧
  (∀ (n : Nat) (i : Fin (n - 1)), groupImage n (Equiv.swap (lo n i) (hi n i)) = s n i) ∧
  let rc := fun (n : Nat) (shape : Shape n) (U : Tab n shape) =>
    let stabilizers := _root_.TableauRowColumnStabilizers n shape U
    let rows := stabilizers.2.2.1
    let cols := stabilizers.2.2.2.1
    let rowPerms := @Finset.filter (W n) (fun w => w ∈ rows) (Classical.decPred _) Finset.univ
    let colPerms := @Finset.filter (W n) (fun w => w ∈ cols) (Classical.decPred _) Finset.univ
    ((hookProduct n shape : Complex)⁻¹) •
      (Finset.sum rowPerms (fun w => groupImage n w) *
        Finset.sum colPerms (fun w => ((Equiv.Perm.sign w : Int) : Complex) • groupImage n w))
  (∀ (n : Nat) (shapeT shapeS : Shape n) (T : Tab n shapeT) (S : Tab n shapeS),
    _root_.StandardYoungTableau.2.1 n shapeT T →
    _root_.StandardYoungTableau.2.1 n shapeS S →
    shapeT ≠ shapeS →
    ∀ f : P n, MvPolynomial.IsSymmetric f →
      let eT := rc n shapeT T
      let eS := rc n shapeS S
      eT * dot n f * eS = dot n f * eT * eS ∧
      dot n f * eT * eS = 0 ∧
      ∀ g : P n, eT * dot n (f * g) * eS = dot n f * (eT * dot n g * eS)) ∧
  let column : Shape 3 := ⟨YoungDiagram.ofRowLens [1, 1, 1] (by decide), by decide⟩
  let hook : Shape 3 := ⟨YoungDiagram.ofRowLens [2, 1] (by decide), by decide⟩
  let row : Shape 3 := ⟨YoungDiagram.ofRowLens [3] (by decide), by decide⟩
  let prefixSum := fun (shape : Shape 3) (k : Nat) =>
    Finset.sum (Finset.range k) (YoungDiagram.rowLen shape.val)
  let strict := fun a b : Shape 3 => a ≠ b ∧ ∀ k : Nat, prefixSum a k ≤ prefixSum b k
  let cover := fun a b : Shape 3 => strict a b ∧ ¬ ∃ c : Shape 3, strict a c ∧ strict c b
  cover column hook ∧ cover hook row ∧
  ∃ (T : Tab 3 column) (S : Tab 3 hook) (R : Tab 3 row)
    (b : Module.Basis ((Fin 3 → Nat) × W 3) Complex (H 3)),
    _root_.StandardYoungTableau.2.1 3 column T ∧
    _root_.StandardYoungTableau.2.1 3 hook S ∧
    _root_.StandardYoungTableau.2.1 3 row R ∧
    cellAt 3 column T = ![(0, 0), (1, 0), (2, 0)] ∧
    cellAt 3 hook S = ![(0, 0), (0, 1), (1, 0)] ∧
    cellAt 3 row R = ![(0, 0), (0, 1), (0, 2)] ∧
    (∀ (a : Fin 3 → Nat) (w : W 3),
      b (a, w) =
        List.prod (List.ofFn (fun i : Fin 3 => x 3 i ^ a i)) * groupImage 3 w) ∧
    let eT := rc 3 column T
    let eS := rc 3 hook S
    let g : P 3 := MvPolynomial.X 0
    let f : P 3 := MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2
    let corner := eT * dot 3 g * eS
    let leadCoeff : P 3 :=
      (18 : Complex)⁻¹ • (MvPolynomial.X 0 - 2 * MvPolynomial.X 1 + MvPolynomial.X 2)
    let positiveSymmetricIdeal : Ideal (P 3) :=
      Ideal.span {p | MvPolynomial.IsSymmetric p ∧ MvPolynomial.constantCoeff p = 0}
    (∀ (a : Fin 3 →₀ Nat) (w : W 3), 1 < Finsupp.degree a →
      Module.Basis.repr b corner (Finsupp.equivFunOnFinite a, w) = 0) ∧
    (∀ a : Fin 3 →₀ Nat, Finsupp.degree a = 1 →
      Module.Basis.repr b corner (Finsupp.equivFunOnFinite a, 1) =
        AddMonoidAlgebra.coeff leadCoeff a) ∧
    leadCoeff ≠ 0 ∧
    MvPolynomial.IsSymmetric f ∧
    dot 3 f ≠ 0 ∧
    (∀ h : H 3, dot 3 f * h = h * dot 3 f) ∧
    f * g ∈ positiveSymmetricIdeal ∧
    eT * dot 3 (f * g) * eS = dot 3 f * corner ∧
    dot 3 f * corner ≠ 0
) :=
(open SymIdealProof in
by
  -- Manuscript §4, “Symmetric polynomials versus their ideal,” p. 8.
  -- In “Some further observations” of MO469530, the source says “so it
  -- suffices to consider P(x) in (polynomials) mod (positive degree
  -- symmetric polynomials)”.
  -- The degree-one identity coefficient (x₁ - 2*x₂ + x₃)/18 and the
  -- nonzero central multiplier x₁+x₂+x₃ disprove that reduction in the
  -- original algebra. The generator signs are those of (1), and the
  -- projectors are the normalized row-column formula (3).
  -- The registered PBW basis and crossing bound give the symbol.
  -- TableauRowColumnStabilizers identifies the coordinate filters, and
  -- DominanceOnPartitions supplies antisymmetry and prefix saturation.
  -- https://mathoverflow.net/questions/469530
  refine ⟨D, G, ?_, ?_, ?_⟩
  · exact DegenerateAffineHeckeAlgebra.polynomial_X Complex
  · exact DegenerateAffineHeckeAlgebra.permutation_adjacent Complex
  · constructor
    · intro n d e T S _ _ hne f hf
      change rc T * D n f * rc S = D n f * rc T * rc S ∧
        D n f * rc T * rc S = 0 ∧
        ∀ g, rc T * D n (f * g) * rc S = D n f * (rc T * D n g * rc S)
      refine ⟨by rw [symmetric_central hf (rc T)], ?_, ?_⟩
      · rw [mul_assoc, distinct_rc_zero T S hne, mul_zero]
      · intro g
        rw [map_mul, ← mul_assoc (rc T), ← symmetric_central hf (rc T)]
        simp only [mul_assoc]
    · refine ⟨column_hook_cover, hook_row_cover, columnT, hookT, rowT, B 3,
        column_standard, hook_standard, row_standard, rfl, rfl, rfl, ?_, ?_, ?_,
        lead_ne_zero, symmetricSum_symmetric, ?_, symmetric_central symmetricSum_symmetric,
        symmetricSum_mul_mem, ?_, dot_mul_ne_zero symmetricSum_ne_zero corner_ne_zero⟩
      · intro a w
        exact HeckePBW.basis_apply Complex 3 (a, w)
      · intro a w ha
        exact corner_gt_one ha w
      · intro a ha
        exact corner_identity ha
      · intro h
        change D 3 symmetricSum = 0 at h
        exact symmetricSum_ne_zero ((HeckePBW.polynomial_injective Complex 3)
          (h.trans (map_zero (D 3)).symm))
      · have h := symmetric_central symmetricSum_symmetric (rc columnT)
        change rc columnT * D 3 (symmetricSum * MvPolynomial.X 0) * rc hookT =
          D 3 symmetricSum * threeCorner
        rw [map_mul, ← mul_assoc (rc columnT), ← h]
        simp only [threeCorner, mul_assoc]
)

#print axioms FailureOfSymmetricIdealReduction
