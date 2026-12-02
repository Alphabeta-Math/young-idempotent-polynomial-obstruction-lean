import Proofs.DegenerateAffineHeckePBW
import Proofs.TableauRowColumnStabilizers

namespace ParabolicSandwich
open DegenerateAffineHeckeAlgebra HeckePBW
open scoped BigOperators

noncomputable section

/- Ian Xiao, A parabolic obstruction to polynomial collapse between Young
   idempotents, §2, Theorem 1, step 1, equations (7)–(8).
   https://github.com/Alphabeta-Math/young-idempotent-polynomial-obstruction-lean/blob/main/english/young-idempotent-polynomial-obstruction.tex

   The registered DegenerateAffineHeckePBW supplier provides the subgroup
   straightening and the ordered polynomial evaluation. Its group map is
   DegenerateAffineHeckeAlgebra.permutation, whose adjacent images agree
   with the reviewed quotient generators. The registered tableau suppliers
   provide inverse labelings, standardness and the coordinate stabilizers.

   MathOverflow 469530, “Some further observations”, infers a reduction
   modulo the positive-degree symmetric ideal. Manuscript §4 exhibits
   (x₁ - 2*x₂ + x₃)/18 as the leading identity coefficient of the
   three-strand column–hook sandwich with x₁. Multiplication by the
   nonzero symmetric polynomial x₁ + x₂ + x₃ preserves nonvanishing by
   PBW. The factorization here takes place in the original algebra.
   https://mathoverflow.net/questions/469530
-/

abbrev H := DegenerateAffineHeckeAlgebra.Quotient Complex 4
abbrev P := MvPolynomial (Fin 4) Complex
abbrev W := Equiv.Perm (Fin 4)
abbrev g := permutation Complex 4
abbrev poly := polynomial Complex 4

def J : Subgroup W where
  carrier := {w | w 3 = 3}
  one_mem' := rfl
  mul_mem' := by
    intro u v hu hv
    change u 3 = 3 at hu
    change v 3 = 3 at hv
    change u (v 3) = 3
    rw [hv, hu]
  inv_mem' := by
    intro u hu
    change u 3 = 3 at hu
    change u.symm 3 = 3
    exact (congrArg u.symm hu.symm).trans (u.symm_apply_apply 3)

def parabolicPerms : Finset W := Finset.univ.filter (fun w : W => w 3 = 3)

theorem mem_parabolicPerms (w : W) : w ∈ parabolicPerms ↔ w ∈ J := by
  simp only [parabolicPerms, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

def permSign (w : W) : Complex := ((Equiv.Perm.sign w : Int) : Complex)
def A : H := ∑ w ∈ parabolicPerms, permSign w • g w
def B : H := ∑ w ∈ parabolicPerms, g w

theorem mul_B {u : W} (hu : u ∈ J) : g u * B = B := by
  unfold B
  simp only [Finset.mul_sum, ← map_mul]
  refine Finset.sum_bij' (fun w _ => u * w) (fun w _ => u⁻¹ * w) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    exact (mem_parabolicPerms _).2 (J.mul_mem hu ((mem_parabolicPerms w).1 hw))
  · intro w hw
    exact (mem_parabolicPerms _).2 (J.mul_mem (J.inv_mem hu) ((mem_parabolicPerms w).1 hw))
  · intro w _
    exact inv_mul_cancel_left u w
  · intro w _
    exact mul_inv_cancel_left u w
  · intros
    rfl

private def parabolicWords : List (List (Fin 3)) :=
  [[], [0], [1], [0, 1], [1, 0], [0, 1, 0]]

private theorem parabolicWord (w : W) (hw : w ∈ J) :
    ∃ v : List (Fin 3), wordPerm 4 v = w ∧ ∀ i ∈ v, adj 4 i ∈ J := by
  have h : ∀ u : W, u 3 = 3 → u ∈ parabolicWords.map (wordPerm 4) := by decide
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (h w hw)
  refine ⟨v, rfl, ?_⟩
  have indices : ∀ v ∈ parabolicWords, ∀ i ∈ v, adj 4 i ∈ J := by
    change ∀ v ∈ parabolicWords, ∀ i ∈ v, adj 4 i 3 = 3
    decide
  exact indices v hv

theorem poly_monomial_coeff (a : Fin 4 →₀ Nat) (c : Complex) :
    poly (MvPolynomial.monomial a c) = c • ordered Complex 4 a := by
  have h : MvPolynomial.monomial a c =
      MvPolynomial.C c * MvPolynomial.monomial a (1 : Complex) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [h, map_mul]
  change poly (algebraMap Complex P c) * _ = _
  rw [AlgHom.commutes, ← Algebra.smul_def, polynomial_monomial]

theorem poly_coeff_sum (F : P) :
    poly F = ∑ a ∈ F.support, F.coeff a • ordered Complex 4 a := by
  calc
    poly F = poly (∑ a ∈ F.support, MvPolynomial.monomial a (F.coeff a)) :=
      congrArg poly (MvPolynomial.support_sum_monomial_coeff F).symm
    _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl (fun a _ => poly_monomial_coeff a _)

private def dotList (a : Fin 4 → Nat) : List (Fin 4) :=
  List.replicate (a 0) 0 ++ List.replicate (a 1) 1 ++
    List.replicate (a 2) 2 ++ List.replicate (a 3) 3

private theorem dotList_ordered (a : Fin 4 → Nat) :
    dotWord Complex 4 (dotList a) = ordered Complex 4 a := by
  simp only [dotList, dotWord, List.map_append, List.map_replicate, List.prod_append,
    List.prod_replicate, ordered, List.ofFn_succ, List.prod_cons, List.ofFn_zero,
    List.prod_nil, mul_one]
  simp only [mul_assoc]
  rfl

private theorem perm_mul_dotWord_mem (w : W) (hw : w ∈ J) (l : List (Fin 4)) :
    g w * dotWord Complex 4 l ∈ wordSpan Complex 4 J l.length := by
  obtain ⟨v, rfl, hv⟩ := parabolicWord w hw
  clear hw
  have h (l' : List (Fin 4)) (hl : l'.length ≤ l.length) :
      g (wordPerm 4 v) * (dotWord Complex 4 l' * g 1) ∈ wordSpan Complex 4 J l.length := by
    have hbase := mem_wordSpan Complex 4 J l.length l' 1 hl J.one_mem
    induction v with
    | nil => simpa [wordPerm] using hbase
    | cons i v ih =>
      have hi := hv i (List.mem_cons_self ..)
      have htail := ih (fun j hj => hv j (List.mem_cons_of_mem _ hj))
      change g (adj 4 i * wordPerm 4 v) * _ ∈ _
      rw [map_mul, mul_assoc, permutation_adj]
      exact reflection_mul_mem_wordSpan Complex 4 J l.length i hi htail
  simpa only [map_one, mul_one] using h l le_rfl

/- Manuscript §2, Theorem 1, step 1, equation (8).
   The PBW supplier's subgroup straightening keeps every group index of A F
   in J. We apply right absorption by B to each supported term immediately.
   This gives the polynomial directly and avoids a separate comparison of
   the equal group coefficients of the already multiplied expression A F B. -/
theorem factorization (F : P) : ∃ DF : P, A * poly F * B = poly DF * B := by
  let product : H →ₗ[Complex] H := LinearMap.mulRight Complex B
  let N := LinearMap.range (product.comp poly.toLinearMap)
  have absorb (m : Nat) : wordSpan Complex 4 J m ≤ N.comap product := by
    apply (wordSpan_le_orderedSpan Complex 4 J m).trans
    apply Submodule.span_le.mpr
    rintro _ ⟨a, w, _, hw, rfl⟩
    change ∃ p : P, poly p * B = (ordered Complex 4 a * g w) * B
    exact ⟨mono Complex 4 a, by rw [polynomial_ordered, mul_assoc, mul_B hw]⟩
  have hperm (w : W) (hw : w ∈ J) : g w * poly F * B ∈ N := by
    rw [poly_coeff_sum, Finset.mul_sum, Finset.sum_mul]
    apply N.sum_mem
    intro a _
    rw [mul_smul_comm, smul_mul_assoc]
    apply N.smul_mem
    have h := perm_mul_dotWord_mem w hw (dotList a)
    rw [dotList_ordered] at h
    exact absorb _ h
  have h : A * poly F * B ∈ N := by
    unfold A
    rw [Finset.sum_mul, Finset.sum_mul]
    apply N.sum_mem
    intro w hw
    simp only [smul_mul_assoc]
    exact N.smul_mem _ (hperm w ((mem_parabolicPerms w).1 hw))
  change ∃ p : P, poly p * B = A * poly F * B at h
  exact h.elim fun p hp => ⟨p, hp.symm⟩

end
end ParabolicSandwich
