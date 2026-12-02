import Proofs.ParabolicSandwichFactorization
import Proofs.ParabolicSandwichDegreeGap
import Proofs.DegenerateAffineHeckePBW
import Proofs.DominanceOnPartitions

set_option maxHeartbeats 2000000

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
  subst w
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
  have h₃ := mul_group (cross 1 a [0, b 0] (by simp)) (b * c)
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
  let q : E × W := (powers [a 0, (a * b) 0], a * b * c)
  have hq : word [a 0, (a * b) 0] * g (a * b * c) = pbw q := by
    calc
      _ = HeckePBW.ordered Complex 4 q.1 * g q.2 :=
        congrArg (fun z : H => z * g q.2) (HeckePBW.dotWord_ordered Complex 4 _)
      _ = pbw q := (HeckePBW.basis_apply Complex 4 q).symm
  rw [hz, hq]
  change pbw.repr (pbw q) p = if q = p then 1 else 0
  rw [Module.Basis.repr_self, Finsupp.single_apply]

private theorem exponent_eq (j k : Fin 4) :
    powers [j, k] = square ↔ j = 0 ∧ k = 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    simp only [powers, HeckePBW.wordPowers, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Finsupp.add_apply,
      Finsupp.single_apply, square] at h0
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp_all
  · rintro ⟨rfl, rfl⟩
    funext i
    by_cases hi : i = 0
    · subst i
      simp [powers, HeckePBW.wordPowers, square]
    · simp [powers, HeckePBW.wordPowers, square, hi]

private theorem triple_square (a b c : W) :
    coord (square, r23) (g a * x 0 * g b * x 0 * g c) =
      if a 0 = 0 ∧ b 0 = 0 ∧ a * b * c = r23 then 1 else 0 := by
  classical
  rw [triple_coord a b c _ (by decide)]
  congr 1
  rw [Prod.mk.injEq, exponent_eq]
  apply propext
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

private abbrev rowPrefix (d : Shape) (k : Nat) := ∑ i ∈ Finset.range k, d.val.rowLen i
private def strictDom (d e : Shape) := d ≠ e ∧ ∀ k, rowPrefix d k ≤ rowPrefix e k
private def cover (d e : Shape) := strictDom d e ∧ ¬ ∃ f, strictDom d f ∧ strictDom f e

private theorem strict_of_prefix (d e : Shape) (hne : d ≠ e)
    (h : ∀ k : Fin 4, rowPrefix d k ≤ rowPrefix e k) : strictDom d e := by
  refine ⟨hne, fun k => ?_⟩
  by_cases hk : k < 4
  · exact h ⟨k, hk⟩
  · have full := (DominanceOnPartitions 4).2.property.2.2.2.2
    have hd : rowPrefix d k = 4 := full d k ((length_le_four d).trans (by omega))
    have he : rowPrefix e k = 4 := full e k ((length_le_four e).trans (by omega))
    rw [hd, he]

/- The size-four enumeration rules out an intermediate shape for each
   cover by comparing just the first or second row prefix. -/
private theorem coverTS : cover shapeT shapeS := by
  have hprefix : ∀ k : Fin 4, rowPrefix shapeT k ≤ rowPrefix shapeS k := by
    simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, shapeS]
    decide
  refine ⟨strict_of_prefix _ _ ?_ hprefix, ?_⟩
  · intro h
    have hne : rowPrefix shapeT 2 ≠ rowPrefix shapeS 2 := by
      simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, shapeS]
      decide
    exact hne (congrArg (fun d => rowPrefix d 2) h)
  · rintro ⟨f, hTf, hfS⟩
    rcases shapes_four f with rfl | rfl | rfl | rfl | rfl
    · have hn : ¬ rowPrefix shapeT 1 ≤ rowPrefix bottom 1 := by
        simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeT, bottom]
        decide
      exact hn (hTf.2 1)
    · exact hTf.1 rfl
    · exact hfS.1 rfl
    · have hn : ¬ rowPrefix shapeR 1 ≤ rowPrefix shapeS 1 := by
        simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeR, shapeS]
        decide
      exact hn (hfS.2 1)
    · have hn : ¬ rowPrefix top 1 ≤ rowPrefix shapeS 1 := by
        simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, top, shapeS]
        decide
      exact hn (hfS.2 1)

private theorem coverSR : cover shapeS shapeR := by
  have hprefix : ∀ k : Fin 4, rowPrefix shapeS k ≤ rowPrefix shapeR k := by
    simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeR]
    decide
  refine ⟨strict_of_prefix _ _ ?_ hprefix, ?_⟩
  · intro h
    have hne : rowPrefix shapeS 1 ≠ rowPrefix shapeR 1 := by
      simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeR]
      decide
    exact hne (congrArg (fun d => rowPrefix d 1) h)
  · rintro ⟨f, hSf, hfR⟩
    rcases shapes_four f with rfl | rfl | rfl | rfl | rfl
    · have hn : ¬ rowPrefix shapeS 1 ≤ rowPrefix bottom 1 := by
        simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, bottom]
        decide
      exact hn (hSf.2 1)
    · have hn : ¬ rowPrefix shapeS 2 ≤ rowPrefix shapeT 2 := by
        simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, shapeS, shapeT]
        decide
      exact hn (hSf.2 2)
    · exact hSf.1 rfl
    · exact hfR.1 rfl
    · have hn : ¬ rowPrefix top 1 ≤ rowPrefix shapeR 1 := by
        simp only [rowPrefix, YoungDiagram.rowLen_eq_card, YoungDiagram.row, top, shapeR]
        decide
      exact hn (hfR.2 1)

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
  rw [mul_comm (u.1 : Complex)]

private theorem sumTerms_mul (l m : List Term) :
    sumTerms (mulTerms l m) = sumTerms l * sumTerms m := by
  induction l with
  | nil => simp [sumTerms, mulTerms]
  | cons u l ih =>
    have hhead : ((m.map (mulTerm u)).map weight).sum = weight u * sumTerms m := by
      rw [List.map_map]
      change (m.map (fun v => weight (mulTerm u v))).sum = _
      simp only [weight_mul, List.sum_map_mul_left, sumTerms]
    change (((m.map (mulTerm u)) ++ mulTerms l m).map weight).sum =
      (weight u + sumTerms l) * sumTerms m
    rw [List.map_append, List.sum_append, hhead, add_mul]
    exact congrArg (weight u * sumTerms m + ·) ih

private def signedJ : List Term := termsJ.map fun w => ((Equiv.Perm.sign w : Int), w)
private def unsignedJ : List Term := termsJ.map fun w => (1, w)
private def pairTerms (s : Int) (w : W) : List Term := [(1, 1), (s, w)]

private theorem sumTerms_signedJ : sumTerms signedJ = A := by
  unfold sumTerms signedJ
  rw [List.map_map, ← List.sum_toFinset _ termsJ_nodup, termsJ_eq]
  rfl

private theorem sumTerms_unsignedJ : sumTerms unsignedJ = B := by
  unfold sumTerms unsignedJ
  rw [List.map_map, ← List.sum_toFinset _ termsJ_nodup, termsJ_eq]
  rw [ParabolicSandwich.B]
  apply Finset.sum_congr rfl
  intro w _
  change ((1 : Int) : Complex) • g w = g w
  simp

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
  have expand (a : Term) :
      weight a * x 0 * sumList m weight * x 0 * sumList n weight =
        sumList m (fun b => sumList n (fun c => weight a * x 0 * weight b * x 0 * weight c)) := by
    rw [left (weight a * x 0), right, right]
    simp only [left]
  have pull (a b c : Term) :
      weight a * x 0 * weight b * x 0 * weight c =
        ((a.1 * b.1 * c.1 : Int) : Complex) • (g a.2 * x 0 * g b.2 * x 0 * g c.2) := by
    simp only [weight, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Int.cast_mul]
    congr 1
    ac_rfl
  change (coord p).toAddMonoidHom
    (sumList l weight * x 0 * sumList m weight * x 0 * sumList n weight) = _
  simp only [right, expand, sumList_hom, LinearMap.toAddMonoidHom_coe]
  simp_rw [pull, map_smul]

private def contribution (a b c : Term) : Int :=
    if a.2 0 = 0 ∧ b.2 0 = 0 ∧ a.2 * b.2 * c.2 = r23 then a.1 * b.1 * c.1 else 0

private theorem sumList_filter {ι M : Type*} [AddMonoid M] (l : List ι) (test : ι → Bool)
    (f : ι → M) (h : ∀ i, test i = false → f i = 0) :
    sumList l f = sumList (l.filter test) f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change f a + sumList l f = _
    rw [ih]
    cases ha : test a
    · simp [ha, h a ha]
    · simp [ha, sumList]

/- Apply the two fixing conditions from manuscript §2 step 3, then check the
   remaining signed count over Int by kernel reduction. In the manuscript's
   one-based labels the contributing triples are (1,(34),1),
   ((23),(24),(23)), and ((23),(34)(24),1), each of weight +1. -/
private theorem coefficient_count :
    sumList termsT (fun a => sumList termsS (fun b =>
      sumList termsR (contribution a b))) = 3 := by
  rw [sumList_filter _ (fun a => decide (a.2 0 = 0)) _
      (by
        intro a ha
        have ha' := of_decide_eq_false ha
        have hzero (b : Term) : contribution a b = fun _ => 0 :=
          funext fun c => by simp [contribution, ha']
        simp [sumList, hzero])]
  have filterS (a : Term) :
      sumList termsS (fun b => sumList termsR (contribution a b)) =
        sumList (termsS.filter (fun b => decide (b.2 0 = 0)))
          (fun b => sumList termsR (contribution a b)) := by
    apply sumList_filter
    intro b hb
    have hb' := of_decide_eq_false hb
    have hzero : contribution a b = fun _ => 0 :=
      funext fun c => by simp [contribution, hb']
    simp [sumList, hzero]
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
  have cast_sum (l : List Term) (f : Term → Int) :
      (↑(sumList l f) : Complex) = sumList l (fun t => (f t : Complex)) :=
    sumList_hom (Int.castAddHom Complex) l f
  simp_rw [← cast_sum]
  rw [coefficient_count]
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
      apply ite_eq_right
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

/- Manuscript §2 steps 1–2 use the same canonical permutation embedding
   and PBW basis. Identify the existential witnesses of the compiled degree
   gap by their adjacent generators and their ordered basis vectors. -/
private theorem sandwich_gap (F : MvPolynomial (Fin 4) Complex)
    (eval : MvPolynomial (Fin 4) Complex → H)
    (heval : eval F = ParabolicSandwich.poly F)
    (h : rc shapeT T * eval F * rc shapeR R ≠ 0) :
    3 ≤ degree (rc shapeT T * eval F * rc shapeR R) := by
  obtain ⟨f, hf, b, hb, hgap⟩ := ParabolicSandwichDegreeGap
  have hfg : f = g := perm_unique f hf
  subst f
  have hbb : b = pbw := by
    apply Module.Basis.eq_of_apply_eq
    rintro ⟨a, w⟩
    exact (hb a w).trans (HeckePBW.basis_apply Complex 4 (a, w)).symm
  subst b
  obtain ⟨D, _, _, hD⟩ := hgap F
  rw [heval, ParabolicSandwich.poly_coeff_sum, ParabolicSandwich.rc_T,
    ParabolicSandwich.rc_R] at h ⊢
  exact (hD h).2

end
end RowColumnTripleProduct

theorem RowColumnTripleProductDegree : (
let D := DegenerateAffineHeckeAlgebra.{0} 4
let H := RingCon.Quotient (TwoSidedIdeal.ringCon D.1)
let x : Fin 4 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inl i : Sum (Fin 4) (Fin 3)))
let s : Fin 3 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
let dotMonomial := fun (a : Fin 4 → Nat) =>
  List.prod (List.ofFn (fun i : Fin 4 => x i ^ a i))
let eval : MvPolynomial (Fin 4) Complex → H := fun f =>
  Finset.sum (MvPolynomial.support f) fun a =>
    AddMonoidAlgebra.coeff f a • dotMonomial a
let Shape := { μ : YoungDiagram // YoungDiagram.card μ = 4 }
let shapeT : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), by decide⟩
let shapeS : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), by decide⟩
let shapeR : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), by decide⟩
let strictDom := fun (d e : Shape) =>
  d ≠ e ∧ ∀ k : Nat,
    Finset.sum (Finset.range k) (YoungDiagram.rowLen d.val) ≤
      Finset.sum (Finset.range k) (YoungDiagram.rowLen e.val)
let cover := fun (d e : Shape) =>
  strictDom d e ∧ ¬ ∃ f : Shape, strictDom d f ∧ strictDom f e
let cell := fun (shape : Shape) (U : StandardYoungTableau.1 4 shape) (i : Fin 4) =>
  Subtype.val (Equiv.symm U i)
let hookProduct := fun (shape : Shape) =>
  Finset.prod (YoungDiagram.cells (Subtype.val shape)) fun c =>
    1 + (YoungDiagram.rowLen (Subtype.val shape) c.1 - (c.2 + 1)) +
        (YoungDiagram.colLen (Subtype.val shape) c.2 - (c.1 + 1))
let G := Equiv.Perm (Fin 4)
∃ (g : MonoidHom G H) (b : Module.Basis ((Fin 4 → Nat) × G) Complex H)
    (T : StandardYoungTableau.1 4 shapeT) (S : StandardYoungTableau.1 4 shapeS)
    (R : StandardYoungTableau.1 4 shapeR),
  let sign := fun w : G => ((Equiv.Perm.sign w : Int) : Complex)
  let J : Finset G := Finset.filter (fun w : G => w 3 = 3) Finset.univ
  let t := g (Equiv.swap (0 : Fin 4) 3)
  let A : H := Finset.sum J fun w => sign w • g w
  let B : H := Finset.sum J fun w => g w
  let rc := fun (shape : Shape) (U : StandardYoungTableau.1 4 shape) =>
    let stabilizers := TableauRowColumnStabilizers 4 shape U
    let rows := stabilizers.2.2.1
    let cols := stabilizers.2.2.2.1
    let rowPerms : Finset G := @Finset.filter G (fun w => w ∈ rows) (Classical.decPred _) Finset.univ
    let colPerms : Finset G := @Finset.filter G (fun w => w ∈ cols) (Classical.decPred _) Finset.univ
    ((hookProduct shape : Complex)⁻¹) •
      (Finset.sum rowPerms (fun w => g w) * Finset.sum colPerms (fun w => sign w • g w))
  let eT := rc shapeT T
  let eS := rc shapeS S
  let eR := rc shapeR R
  let triple := eT * x 0 * eS * x 0 * eR
  let degree := fun (u : H) =>
    Finset.sup (Finsupp.support (Module.Basis.repr b u))
      (fun aw => Finset.sum Finset.univ aw.1)
  let squareExponent : Fin 4 → Nat := fun i => if i = 0 then 2 else 0
  let coeff := Module.Basis.repr b triple (squareExponent, Equiv.swap (2 : Fin 4) 3)
  (∀ i : Fin 3, g (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) ∧
  (∀ (a : Fin 4 → Nat) (w : G), b (a, w) = dotMonomial a * g w) ∧
  StandardYoungTableau.2.1 4 shapeT T ∧ StandardYoungTableau.2.1 4 shapeS S ∧
  StandardYoungTableau.2.1 4 shapeR R ∧
  cell shapeT T = ![(0, 0), (1, 0), (2, 0), (0, 1)] ∧
  cell shapeS S = ![(0, 0), (0, 1), (1, 0), (1, 1)] ∧
  cell shapeR R = ![(0, 0), (0, 1), (0, 2), (1, 0)] ∧
  cover shapeT shapeS ∧ cover shapeS shapeR ∧
  hookProduct shapeT = 8 ∧ hookProduct shapeS = 12 ∧ hookProduct shapeR = 8 ∧
  eT = ((8 : Complex)⁻¹) • ((1 + t) * A) ∧
  eS = ((12 : Complex)⁻¹) •
    ((1 + g (Equiv.swap (0 : Fin 4) 1)) * (1 + g (Equiv.swap (2 : Fin 4) 3)) *
     (1 - g (Equiv.swap (0 : Fin 4) 2)) * (1 - g (Equiv.swap (1 : Fin 4) 3))) ∧
  eR = ((8 : Complex)⁻¹) • (B * (1 - t)) ∧
  degree triple = 2 ∧ coeff = (1 : Complex) / 256 ∧ coeff ≠ 0 ∧
  (∀ F : MvPolynomial (Fin 4) Complex,
    let sandwich := eT * eval F * eR
    sandwich ≠ 0 → 3 ≤ degree sandwich)
) :=
(by
  /- In manuscript §2, use the registered factorization module's concrete
     tableau and projector witnesses. Its maps already are the canonical
     ones of the PBW module, so a separate transport of the tableau data
     across an existential witness is unnecessary.

     MathOverflow 469530 (https://mathoverflow.net/questions/469530), in
     “Some further observations”, infers reduction by
     the positive-degree symmetric ideal from vanishing for symmetric f.
     Manuscript §4 gives the nonzero top identity coefficient
     (x₁ - 2x₂ + x₃)/18 of e_column x₁ e_hook in the three-strand algebra;
     multiplication by x₁ + x₂ + x₃ preserves nonvanishing by PBW.
     The calculation here takes place in the original presented algebra. -/
  intro D H x s dotMonomial eval Shape shapeT shapeS shapeR strictDom cover cell hookProduct G
  refine ⟨ParabolicSandwich.g, HeckePBW.basis Complex 4,
    ParabolicSandwich.T, ParabolicSandwich.S, ParabolicSandwich.R, ?_⟩
  intro sign J t A B rc eT eS eR triple degree squareExponent coeff
  refine ⟨DegenerateAffineHeckeAlgebra.permutation_adjacent Complex 4,
    fun a w => HeckePBW.basis_apply Complex 4 (a, w),
    ParabolicSandwich.standard_T, ParabolicSandwich.standard_S, ParabolicSandwich.standard_R,
    rfl, rfl, rfl, RowColumnTripleProduct.coverTS, RowColumnTripleProduct.coverSR,
    ParabolicSandwich.hooks_T, ParabolicSandwich.hooks_S, ParabolicSandwich.hooks_R,
    ParabolicSandwich.rc_T, ParabolicSandwich.rc_S, ParabolicSandwich.rc_R,
    RowColumnTripleProduct.degree_triple, RowColumnTripleProduct.top_coefficient, ?_, ?_⟩
  · change RowColumnTripleProduct.coord
      (RowColumnTripleProduct.square, ParabolicSandwich.r23) RowColumnTripleProduct.triple ≠ 0
    rw [RowColumnTripleProduct.top_coefficient]
    norm_num
  · intro F sandwich hs
    exact RowColumnTripleProduct.sandwich_gap F eval
      (ParabolicSandwich.poly_coeff_sum F).symm hs)

#print axioms RowColumnTripleProductDegree
