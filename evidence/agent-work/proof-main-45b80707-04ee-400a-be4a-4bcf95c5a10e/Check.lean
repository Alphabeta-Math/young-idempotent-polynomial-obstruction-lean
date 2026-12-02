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

end
end RowColumnTripleProduct
