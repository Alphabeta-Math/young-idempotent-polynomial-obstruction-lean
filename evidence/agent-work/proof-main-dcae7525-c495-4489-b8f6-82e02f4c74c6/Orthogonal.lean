import Common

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
