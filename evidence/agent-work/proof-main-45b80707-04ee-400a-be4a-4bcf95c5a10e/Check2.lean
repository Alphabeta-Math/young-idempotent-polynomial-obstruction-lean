import Proofs.ParabolicSandwichFactorization
import Proofs.ParabolicSandwichDegreeGap
import Proofs.DegenerateAffineHeckePBW
import Proofs.DominanceOnPartitions
namespace RowColumnTripleProduct

noncomputable section
open scoped BigOperators
open DegenerateAffineHeckeAlgebra
open ParabolicSandwich (H W g A B rc T S R shapeT shapeS shapeR Shape parabolicPerms
  permSign t r01 r23 c02 c13)

private abbrev x := dot Complex (d := 4)
private abbrev E := Fin 4 → Nat
private abbrev Basis := Module.Basis (E × W) Complex H
private abbrev pbw : Basis := HeckePBW.basis Complex 4
private abbrev word := HeckePBW.dotWord Complex 4
private abbrev powers (l : List (Fin 4)) : E := HeckePBW.wordPowers 4 l
private abbrev span (m : Nat) := HeckePBW.wordSpan Complex 4 ⊤ m

private def coord (p : E × W) : H →ₗ[Complex] Complex :=
  (Finsupp.lapply p).comp pbw.repr.toLinearMap

private def degree (u : H) : Nat := pbw.repr u |>.support.sup (fun p => ∑ i, p.1 i)
private def square : E := fun i => if i = 0 then 2 else 0

private theorem perm_unique (f : W →* H)
    (hf : ∀ i : Fin 3, f (HeckePBW.adj 4 i) = reflection Complex i) : f = g := by
  ext w
  obtain ⟨l, hl⟩ := HeckePBW.word_exists 4 w
  rw [← hl]
  induction l with
  | nil => simp [HeckePBW.wordPerm]
  | cons i l ih =>
    change f (HeckePBW.adj 4 i * HeckePBW.wordPerm 4 l) =
      g (HeckePBW.adj 4 i * HeckePBW.wordPerm 4 l)
    rw [map_mul, map_mul, hf, HeckePBW.permutation_adj, ih]

private theorem span_word {m : Nat} (l : List (Fin 4)) (w : W) (hl : l.length ≤ m) :
    word l * g w ∈ span m :=
  HeckePBW.mem_wordSpan Complex 4 ⊤ m l w hl (Subgroup.mem_top w)

private theorem cross (m : Nat) (w : W) (l : List (Fin 4)) (hl : l.length ≤ m + 1) :
    g w * word l - word (l.map w) * g w ∈ span m := by
  obtain ⟨v, rfl⟩ := HeckePBW.word_exists 4 w
  exact HeckePBW.cross_permutation_bound Complex 4 ⊤ m v
    (fun _ _ => Subgroup.mem_top _) l hl

private theorem mul_group {m : Nat} {u : H} (hu : u ∈ span m) (w : W) :
    u * g w ∈ span m := by
  have hle : span m ≤ (span m).comap (LinearMap.mulRight Complex (g w)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, v, hl, _, rfl⟩
    change (word l * g v) * g w ∈ span m
    simpa only [map_mul, mul_assoc] using span_word l (v * w) hl
  exact hle hu

private theorem dot_mul {m : Nat} (j : Fin 4) {u : H} (hu : u ∈ span m) :
    x j * u ∈ span (m + 1) := by
  have hle : span m ≤ (span (m + 1)).comap (LinearMap.mulLeft Complex (x j)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, w, hl, _, rfl⟩
    change x j * (word l * g w) ∈ span (m + 1)
    simpa only [HeckePBW.dotWord, List.map_cons, List.prod_cons, mul_assoc] using
      span_word (j :: l) w (Nat.succ_le_succ hl)
  exact hle hu

private theorem group_mul {m : Nat} (w : W) {u : H} (hu : u ∈ span m) :
    g w * u ∈ span m := by
  have hle : span m ≤ (span m).comap (LinearMap.mulLeft Complex (g w)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, v, hl, _, rfl⟩
    change g w * (word l * g v) ∈ span m
    have herr := mul_group (cross m w l (hl.trans (Nat.le_succ _))) v
    have hlead := span_word (l.map w) (w * v) (by simpa only [List.length_map] using hl)
    simpa only [sub_mul, map_mul, mul_assoc, sub_add_cancel] using
      Submodule.add_mem (span m) herr hlead
  exact hle hu

private theorem coord_zero {m : Nat} {u : H} (h : u ∈ span m)
    (p : E × W) (hp : m < ∑ i, p.1 i) : coord p u = 0 :=
  HeckePBW.repr_wordSpan_zero Complex 4 pbw (HeckePBW.basis_apply Complex 4) ⊤ m h p
    (Or.inl hp)

/- Manuscript §2 step 3. Cross the inner permutation through one dot,
   then the outer permutation through two dots. The verified crossing
   bound makes both discarded terms lie in the span of degree ≤ 1. -/
private theorem triple_error (a b c : W) :
    g a * x 0 * g b * x 0 * g c -
      word [a 0, (a * b) 0] * g (a * b * c) ∈ span 1 := by
  have h₁ : g b * x 0 - x (b 0) * g b ∈ span 0 := by
    simpa only [HeckePBW.dotWord, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] using cross 0 b [0] (by decide)
  have h₂ := mul_group (group_mul a (dot_mul 0 h₁)) c
  have h₃ := mul_group (cross 1 a [0, b 0] (by decide)) (b * c)
  change (g a * (x 0 * (g b * x 0 - x (b 0) * g b))) * g c ∈ span 1 at h₂
  simp only [mul_sub, sub_mul, ← mul_assoc] at h₂
  simp only [HeckePBW.dotWord, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, ← mul_assoc, sub_mul, map_mul] at h₃ ⊢
  change g a * x 0 * g b * x 0 * g c -
      x (a 0) * x ((a * b) 0) * g a * g b * g c ∈ span 1
  exact (sub_add_sub_cancel _ _ _).subst (Submodule.add_mem (span 1) h₂ h₃)

private theorem triple_coord (a b c : W) (p : E × W) (hp : 2 ≤ ∑ i, p.1 i) :
    coord p (g a * x 0 * g b * x 0 * g c) =
      if (powers [a 0, (a * b) 0], a * b * c) = p then 1 else 0 := by
  classical
  have hz := coord_zero (triple_error a b c) p (by omega)
  rw [map_sub, sub_eq_zero] at hz
  rw [hz]
  change pbw.repr (word [a 0, (a * b) 0] * g (a * b * c)) p = _
  rw [HeckePBW.dotWord_ordered]
  change pbw.repr (HeckePBW.family Complex 4 _) p = _
  rw [← HeckePBW.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]

private theorem exponent_eq (j k : Fin 4) :
    powers [j, k] = square ↔ j = 0 ∧ k = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [powers, HeckePBW.wordPowers, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply,
      Finsupp.single_apply, square, if_pos rfl] at h0
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp_all
  · rintro ⟨rfl, rfl⟩
    funext i
    by_cases hi : i = 0
    · subst i
      simp [HeckePBW.wordPowers, square, Finsupp.single_apply]
    · have h₀ : (0 : Fin 4) ≠ i := Ne.symm hi
      simp [HeckePBW.wordPowers, square, Finsupp.single_apply, hi, h₀]

private theorem triple_square (a b c : W) :
    coord (square, r23) (g a * x 0 * g b * x 0 * g c) =
      if a 0 = 0 ∧ b 0 = 0 ∧ a * b * c = r23 then 1 else 0 := by
  classical
  rw [triple_coord a b c _ (by decide)]
  congr 1
  rw [Prod.mk.injEq, exponent_eq]
  constructor
  · rintro ⟨⟨ha, hab⟩, hc⟩
    exact ⟨ha, a.injective (hab.trans ha.symm), hc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨ha, (congrArg a hb).trans ha⟩, hc⟩

private def bottom : Shape := ⟨YoungDiagram.ofRowLens [1, 1, 1, 1] (by decide), by decide⟩
private def top : Shape := ⟨YoungDiagram.ofRowLens [4] (by decide), by decide⟩

private theorem rows_four (l : List Nat) (hs : l.SortedGE)
    (hp : ∀ x ∈ l, 0 < x) (ht : l.sum = 4) :
    l = [1, 1, 1, 1] ∨ l = [2, 1, 1] ∨ l = [2, 2] ∨ l = [3, 1] ∨ l = [4] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  · simp at ht
  · simp_all
  · have ha := hp a (by simp)
    have hb := hp b (by simp)
    have hab := (List.pairwise_cons.mp hs.pairwise).1 b (by simp)
    simp at ht ⊢
    omega
  · have ha := hp a (by simp)
    have hb := hp b (by simp)
    have hc := hp c (by simp)
    have hab := (List.pairwise_cons.mp hs.pairwise).1 b (by simp)
    have hbc := (List.pairwise_cons.mp (List.pairwise_cons.mp hs.pairwise).2).1 c (by simp)
    simp at ht ⊢
    omega
  · have ha := hp a (by simp)
    have hb := hp b (by simp)
    have hc := hp c (by simp)
    have hd := hp d (by simp)
    simp at ht ⊢
    omega
  · have ha := hp a (by simp)
    have hb := hp b (by simp)
    have hc := hp c (by simp)
    have hd := hp d (by simp)
    have he := hp e (by simp)
    simp only [List.sum_cons] at ht
    omega

private theorem shape_of_rows (d : Shape) (l : List Nat) (hs : l.SortedGE)
    (hl : d.val.rowLens = l) : d.val = YoungDiagram.ofRowLens l hs := by
  calc
    d.val = YoungDiagram.ofRowLens d.val.rowLens d.val.rowLens_sorted :=
      YoungDiagram.ofRowLens_to_rowLens_eq_self.symm
    _ = YoungDiagram.ofRowLens l hs := by congr

private theorem shapes_four (d : Shape) :
    d = bottom ∨ d = shapeT ∨ d = shapeS ∨ d = shapeR ∨ d = top := by
  rcases rows_four d.val.rowLens d.val.rowLens_sorted d.val.pos_of_mem_rowLens
      (d.val.sum_rowLens_eq_card.trans d.property) with h | h | h | h | h
  · exact Or.inl (Subtype.ext (shape_of_rows d _ (by decide) h))
  · exact Or.inr (Or.inl (Subtype.ext (shape_of_rows d _ (by decide) h)))
  · exact Or.inr (Or.inr (Or.inl (Subtype.ext (shape_of_rows d _ (by decide) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext (shape_of_rows d _ (by decide) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Subtype.ext (shape_of_rows d _ (by decide) h)))))

private theorem length_le_four (d : Shape) : d.val.rowLens.length ≤ 4 := by
  rcases rows_four d.val.rowLens d.val.rowLens_sorted d.val.pos_of_mem_rowLens
      (d.val.sum_rowLens_eq_card.trans d.property) with h | h | h | h | h <;> rw [h] <;> decide

private abbrev prefix (d : Shape) (k : Nat) := ∑ i ∈ Finset.range k, d.val.rowLen i
private def strictDom (d e : Shape) := d ≠ e ∧ ∀ k, prefix d k ≤ prefix e k
private def cover (d e : Shape) := strictDom d e ∧ ¬ ∃ f, strictDom d f ∧ strictDom f e

private theorem strict_of_prefix (d e : Shape) (hne : d ≠ e)
    (h : ∀ k : Fin 4, prefix d k ≤ prefix e k) : strictDom d e := by
  refine ⟨hne, fun k => ?_⟩
  by_cases hk : k < 4
  · exact h ⟨k, hk⟩
  · have full := (DominanceOnPartitions 4).2.property.2.2.2.2
    have hd : prefix d k = 4 := full d k ((length_le_four d).trans (by omega))
    have he : prefix e k = 4 := full e k ((length_le_four e).trans (by omega))
    rw [hd, he]

private theorem coverTS : cover shapeT shapeS := by
  refine ⟨strict_of_prefix _ _ ?_ (by decide), ?_⟩
  · intro h
    exact (by decide : prefix shapeT 2 ≠ prefix shapeS 2) (congrArg (fun d => prefix d 2) h)
  · rintro ⟨f, hTf, hfS⟩
    rcases shapes_four f with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ prefix shapeT 1 ≤ prefix bottom 1) (hTf.2 1)
    · exact hTf.1 rfl
    · exact hfS.1 rfl
    · exact (by decide : ¬ prefix shapeR 1 ≤ prefix shapeS 1) (hfS.2 1)
    · exact (by decide : ¬ prefix top 1 ≤ prefix shapeS 1) (hfS.2 1)

private theorem coverSR : cover shapeS shapeR := by
  refine ⟨strict_of_prefix _ _ ?_ (by decide), ?_⟩
  · intro h
    exact (by decide : prefix shapeS 1 ≠ prefix shapeR 1) (congrArg (fun d => prefix d 1) h)
  · rintro ⟨f, hSf, hfR⟩
    rcases shapes_four f with rfl | rfl | rfl | rfl | rfl
    · exact (by decide : ¬ prefix shapeS 1 ≤ prefix bottom 1) (hSf.2 1)
    · exact (by decide : ¬ prefix shapeS 2 ≤ prefix shapeT 2) (hSf.2 2)
    · exact hSf.1 rfl
    · exact hfR.1 rfl
    · exact (by decide : ¬ prefix top 1 ≤ prefix shapeR 1) (hfR.2 1)

private abbrev Term := Int × W

private def termsJ : List W := [1, r01, Equiv.swap 1 2, c02, r01 * Equiv.swap 1 2,
  Equiv.swap 1 2 * r01]

private theorem termsJ_nodup : termsJ.Nodup := by decide

private theorem termsJ_eq : termsJ.toFinset = parabolicPerms := by
  ext w
  exact (by decide : ∀ v : W, v ∈ termsJ.toFinset ↔ v ∈ parabolicPerms) w

private def weight (v : Term) : H := (v.1 : Complex) • g v.2
private def sumTerms (l : List Term) : H := (l.map weight).sum
private def mulTerm (u v : Term) : Term := (u.1 * v.1, u.2 * v.2)
private def mulTerms (l m : List Term) : List Term := l.flatMap fun u => m.map (mulTerm u)

private theorem weight_mul (u v : Term) : weight (mulTerm u v) = weight u * weight v := by
  simp only [weight, mulTerm, Int.cast_mul, map_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, smul_smul]

private theorem sumTerms_mul (l m : List Term) :
    sumTerms (mulTerms l m) = sumTerms l * sumTerms m := by
  induction l with
  | nil => simp [sumTerms, mulTerms]
  | cons u l ih =>
    simp only [sumTerms, mulTerms, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    rw [ih]
    simp only [Function.comp_apply, weight_mul, List.sum_map_mul_left]

private def signedJ : List Term := termsJ.map fun w => ((Equiv.Perm.sign w : Int), w)
private def unsignedJ : List Term := termsJ.map fun w => (1, w)
private def pairTerms (s : Int) (w : W) : List Term := [(1, 1), (s, w)]

private theorem sumTerms_signedJ : sumTerms signedJ = A := by
  simp only [sumTerms, signedJ, List.map_map, Function.comp_apply, weight,
    ParabolicSandwich.A, permSign, ← List.sum_toFinset _ termsJ_nodup, termsJ_eq]

private theorem sumTerms_unsignedJ : sumTerms unsignedJ = B := by
  simp only [sumTerms, unsignedJ, List.map_map, Function.comp_apply, weight, Int.cast_one,
    one_smul, ParabolicSandwich.B, ← List.sum_toFinset _ termsJ_nodup, termsJ_eq]

private theorem sumTerms_pair (s : Int) (w : W) :
    sumTerms (pairTerms s w) = 1 + (s : Complex) • g w := by
  simp [sumTerms, pairTerms, weight]

private def termsT := mulTerms (pairTerms 1 t) signedJ
private def termsS := mulTerms (mulTerms (mulTerms (pairTerms 1 r01) (pairTerms 1 r23))
  (pairTerms (-1) c02)) (pairTerms (-1) c13)
private def termsR := mulTerms unsignedJ (pairTerms (-1) t)

private abbrev α : Complex := (8 : Complex)⁻¹
private abbrev β : Complex := (12 : Complex)⁻¹

private def unscaled (l m n : List Term) : H :=
    sumTerms l * x 0 * sumTerms m * x 0 * sumTerms n

private def triple : H := rc shapeT T * x 0 * rc shapeS S * x 0 * rc shapeR R

private theorem triple_expand :
    triple = (α * β * α) • unscaled termsT termsS termsR := by
  simp only [triple, ParabolicSandwich.rc_T, ParabolicSandwich.rc_S, ParabolicSandwich.rc_R,
    termsT, termsS, termsR, unscaled, sumTerms_mul, sumTerms_pair, sumTerms_signedJ,
    sumTerms_unsignedJ, Int.cast_one, one_smul, Int.cast_neg, neg_one_smul, ← sub_eq_add_neg,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_assoc]

private def sumList {ι M : Type*} [AddMonoid M] (l : List ι) (f : ι → M) : M :=
    (l.map f).sum

private theorem sumList_hom {ι M N : Type*} [AddMonoid M] [AddMonoid N]
    (f : M →+ N) (l : List ι) (h : ι → M) :
    f (sumList l h) = sumList l (fun i => f (h i)) := by
  induction l <;> simp_all [sumList]

private theorem unscaled_coord (p : E × W) (l m n : List Term) :
    coord p (unscaled l m n) =
      sumList l (fun a => sumList m (fun b => sumList n (fun c =>
        ((a.1 * b.1 * c.1 : Int) : Complex) •
          coord p (g a.2 * x 0 * g b.2 * x 0 * g c.2)))) := by
  have right (a : H) (xs : List Term) (f : Term → H) :
      sumList xs f * a = sumList xs (fun i => f i * a) :=
    (List.sum_map_mul_right _ _ _).symm
  have left (a : H) (xs : List Term) (f : Term → H) :
      a * sumList xs f = sumList xs (fun i => a * f i) :=
    (List.sum_map_mul_left _ _ _).symm
  change coord p (sumList l weight * x 0 * sumList m weight * x 0 * sumList n weight) = _
  rw [right, right, right, right]
  simp only [left, right, ← LinearMap.toAddMonoidHom_coe, sumList_hom, LinearMap.toAddMonoidHom_coe]
  simp only [weight, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul,
    smul_smul, Int.cast_mul, mul_assoc]

private def contribution (a b c : Term) : Int :=
    if a.2 0 = 0 ∧ b.2 0 = 0 ∧ a.2 * b.2 * c.2 = r23 then a.1 * b.1 * c.1 else 0

/- The filters implement the manuscript's two restrictions before checking the
   signed count. The pairs of nonzero rows are precisely the three triples
   in the table preceding equation (10). -/
private theorem sumList_filter {ι M : Type*} [AddMonoid M] (l : List ι) (test : ι → Bool)
    (f : ι → M) (h : ∀ i, test i = false → f i = 0) :
    sumList l f = sumList (l.filter test) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ha : test a <;> simp [sumList, ha, h a ha, ← ih]

private theorem coefficient_count :
    sumList termsT (fun a => sumList termsS (fun b =>
      sumList termsR (contribution a b))) = 3 := by
  rw [sumList_filter _ (fun a => decide (a.2 0 = 0)) _
      (by
        intro a ha
        have ha' := of_decide_eq_false ha
        simp [sumList, contribution, ha'])]
  have filterS (a : Term) :
      sumList termsS (fun b => sumList termsR (contribution a b)) =
        sumList (termsS.filter (fun b => decide (b.2 0 = 0)))
          (fun b => sumList termsR (contribution a b)) := by
    apply sumList_filter
    intro b hb
    have hb' := of_decide_eq_false hb
    simp [sumList, contribution, hb']
  simp_rw [filterS]
  decide

private theorem top_coefficient :
    coord (square, r23) triple = (1 : Complex) / 256 := by
  rw [triple_expand, map_smul, unscaled_coord]
  have h (a b c : Term) :
      ((a.1 * b.1 * c.1 : Int) : Complex) •
        coord (square, r23) (g a.2 * x 0 * g b.2 * x 0 * g c.2) =
        (contribution a b c : Complex) := by
    rw [triple_square]
    by_cases h : a.2 0 = 0 ∧ b.2 0 = 0 ∧ a.2 * b.2 * c.2 = r23 <;>
      simp [contribution, h]
  simp_rw [h]
  simp only [← Int.castAddHom_apply (R := Complex), ← sumList_hom, Int.castAddHom_apply,
    coefficient_count]
  norm_num [α, β]

private theorem degree_triple : degree triple = 2 := by
  have h₀ : ∑ i, square i = 2 := by decide
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro p hp
    by_contra! hdeg
    have hz (a b c : W) : coord p (g a * x 0 * g b * x 0 * g c) = 0 := by
      classical
      rw [triple_coord a b c p (by omega)]
      apply if_neg
      intro he
      have he' : powers [a 0, (a * b) 0] = p.1 := congrArg Prod.fst he
      have hpow := HeckePBW.wordPowers_degree 4 [a 0, (a * b) 0]
      change ∑ i, powers [a 0, (a * b) 0] i = 2 at hpow
      rw [he'] at hpow
      omega
    have hzt : coord p triple = 0 := by
      rw [triple_expand, map_smul, unscaled_coord]
      simp [hz, sumList]
    exact (Finsupp.mem_support_iff.mp hp) hzt
  · rw [← h₀]
    apply Finset.le_sup (f := fun p : E × W => ∑ i, p.1 i) (b := (square, r23))
    exact Finsupp.mem_support_iff.mpr (by
      change coord (square, r23) triple ≠ 0
      rw [top_coefficient]
      norm_num)

end
end RowColumnTripleProduct
