import Mathlib.Combinatorics.Young.YoungDiagram

set_option maxHeartbeats 2000000

noncomputable def DominanceOnPartitions : (∀ n : Nat,
    let Partition := {d : YoungDiagram // YoungDiagram.card d = n}
    let prefixSum := fun (d : Partition) (r : Nat) =>
      Finset.sum (Finset.range r) (YoungDiagram.rowLen d.val)
    Sigma fun (order : PartialOrder Partition) =>
      {incomparable : Partition → Partition → Prop //
        (∀ lam mu : Partition,
          @LE.le Partition order.toLE mu lam ↔
            ∀ r : Nat, 1 ≤ r → prefixSum mu r ≤ prefixSum lam r) ∧
        (∀ lam mu : Partition,
          @LT.lt Partition order.toLT mu lam ↔
            @LE.le Partition order.toLE mu lam ∧ lam ≠ mu) ∧
        (∀ lam mu : Partition,
          incomparable lam mu ↔
            (¬ @LE.le Partition order.toLE mu lam) ∧
            (¬ @LE.le Partition order.toLE lam mu)) ∧
        (∀ d : Partition, ∀ i : Nat,
          (YoungDiagram.rowLens d.val).length ≤ i → YoungDiagram.rowLen d.val i = 0) ∧
        (∀ d : Partition, ∀ r : Nat,
          (YoungDiagram.rowLens d.val).length ≤ r → prefixSum d r = n) }) :=
(by
  intro n
  let Partition := {d : YoungDiagram // YoungDiagram.card d = n}
  -- Zero-based row indices below r represent the first r parts of the partition.
  let prefixSum := fun (d : Partition) (r : Nat) =>
    Finset.sum (Finset.range r) (YoungDiagram.rowLen d.val)
  -- Every occupied row meets the first column by down-closure.
  have row_index_lt (d : Partition) (c : Nat × Nat) (hc : c ∈ d.val.cells) :
      c.1 < (YoungDiagram.rowLens d.val).length := by
    rw [YoungDiagram.length_rowLens, ← YoungDiagram.mem_iff_lt_colLen]
    exact YoungDiagram.up_left_mem d.val (Nat.le_refl _) (Nat.zero_le _) hc
  have padded (d : Partition) (i : Nat) (hi : (YoungDiagram.rowLens d.val).length ≤ i) :
      YoungDiagram.rowLen d.val i = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro h
    have hc : (i, 0) ∈ d.val.cells := YoungDiagram.mem_iff_lt_rowLen.mpr h
    exact Nat.not_lt_of_ge hi (row_index_lt d (i, 0) hc)
  -- Count cells by row over the entire prefix. The row-list sum would first
  -- need to be transported to this prefix when the cutoff exceeds its length.
  have full (d : Partition) (r : Nat) (hr : (YoungDiagram.rowLens d.val).length ≤ r) :
      prefixSum d r = n := by
    have rows : ∀ c ∈ d.val.cells, c.1 ∈ Finset.range r :=
      fun c hc => Finset.mem_range.mpr (Nat.lt_of_lt_of_le (row_index_lt d c hc) hr)
    have total := Finset.card_eq_sum_card_fiberwise rows
    change d.val.cells.card =
      Finset.sum (Finset.range r) (fun i => (YoungDiagram.row d.val i).card)
      at total
    simp only [← YoungDiagram.rowLen_eq_card] at total
    exact total.symm.trans d.property
  -- Above the larger row count both sums are n, and at r = 0 both are zero.
  let precedes := fun (mu lam : Partition) =>
    ∀ r : Fin (max (YoungDiagram.rowLens mu.val).length (YoungDiagram.rowLens lam.val).length + 1),
      prefixSum mu r.val ≤ prefixSum lam r.val
  have precedes_iff (mu lam : Partition) :
      precedes mu lam ↔ ∀ r : Nat, 1 ≤ r → prefixSum mu r ≤ prefixSum lam r := by
    constructor
    · intro h r _
      let stop := max (YoungDiagram.rowLens mu.val).length (YoungDiagram.rowLens lam.val).length
      by_cases hr : r ≤ stop
      · exact h ⟨r, Nat.lt_succ_of_le hr⟩
      · have hs : stop ≤ r := Nat.le_of_lt (Nat.lt_of_not_ge hr)
        rw [full mu r (Nat.le_trans (Nat.le_max_left _ _) hs),
          full lam r (Nat.le_trans (Nat.le_max_right _ _) hs)]
    · intro h r
      by_cases hr : 1 ≤ r.val
      · exact h r.val hr
      · have hz : r.val = 0 := Nat.eq_zero_of_not_pos hr
        simp [prefixSum, hz]
  -- The source recovers the parts from successive equal prefix sums.
  -- Cancel the common shorter prefix in Nat, then recover the cells.
  have antisymm (mu lam : Partition) (h₁ : precedes mu lam) (h₂ : precedes lam mu) :
      mu = lam := by
    have eq_prefix (r : Nat) : prefixSum mu r = prefixSum lam r := by
      cases r with
      | zero => simp [prefixSum]
      | succ r =>
        exact Nat.le_antisymm ((precedes_iff mu lam).mp h₁ _ (Nat.succ_pos _))
          ((precedes_iff lam mu).mp h₂ _ (Nat.succ_pos _))
    have eq_row (i : Nat) : YoungDiagram.rowLen mu.val i = YoungDiagram.rowLen lam.val i := by
      have hs := eq_prefix (i + 1)
      change Finset.sum (Finset.range (i + 1)) (YoungDiagram.rowLen mu.val) =
        Finset.sum (Finset.range (i + 1)) (YoungDiagram.rowLen lam.val) at hs
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hs
      change prefixSum mu i + YoungDiagram.rowLen mu.val i =
        prefixSum lam i + YoungDiagram.rowLen lam.val i at hs
      rw [eq_prefix i] at hs
      exact Nat.add_left_cancel hs
    apply Subtype.ext
    apply YoungDiagram.ext
    apply Finset.ext
    intro ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, eq_row i]
  let order : PartialOrder Partition :=
    { le := precedes
      lt := fun mu lam => precedes mu lam ∧ lam ≠ mu
      le_refl := fun d r => Nat.le_refl (prefixSum d r.val)
      le_trans := fun a b c hab hbc => (precedes_iff a c).mpr fun r hr =>
        Nat.le_trans ((precedes_iff a b).mp hab r hr) ((precedes_iff b c).mp hbc r hr)
      lt_iff_le_not_ge := by
        intro mu lam
        constructor
        · exact fun ⟨h, hne⟩ => ⟨h, fun h' => hne (antisymm lam mu h' h)⟩
        · rintro ⟨h, hnot⟩
          exact ⟨h, fun e => hnot (e ▸ h)⟩
      le_antisymm := antisymm }
  exact ⟨order, ⟨fun lam mu => (¬ precedes mu lam) ∧ (¬ precedes lam mu),
    fun lam mu => precedes_iff mu lam, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, padded, full⟩⟩)

#print axioms DominanceOnPartitions
