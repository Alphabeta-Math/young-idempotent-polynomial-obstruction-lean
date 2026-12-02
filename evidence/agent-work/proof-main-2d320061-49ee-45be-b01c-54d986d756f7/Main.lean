import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Proofs.DegenerateAffineHeckePBW

set_option maxHeartbeats 2000000

namespace ThreeStrandCorner

open scoped BigOperators
open DegenerateAffineHeckeAlgebra

noncomputable section

/- Manuscript §4, “The three-strand examples”. We use the registered PBW
   basis and its straightening lemmas in the same presented quotient.
   HeckePBW.basis_apply gives the checked normal form;
   HeckePBW.reflection_mul_mem_wordSpan, HeckePBW.cross_leading_coeff and
   HeckePBW.repr_wordSpan_zero supply the degree filtration and its top
   coefficient formula. The supplier's adjacent permutation formula is
   DegenerateAffineHeckeAlgebra.permutation_adjacent.
   The degree-three bound is proved on coefficients: a nonzero top
   coefficient has three distinct exponents, since a transposition
   fixing its exponent would negate it. This implements the alternating
   polynomial step without invoking Vandermonde divisibility.

   The separate inference in Fan Zhou, MathOverflow 469530, “Some further
   observations”, about reducing modulo the positive symmetric ideal is
   false in the original algebra. Manuscript §4 records the nonzero leading
   identity coefficient (x₁ - 2x₂ + x₃)/18 of e_column x₁ e_hook;
   its product with x₁+x₂+x₃ remains nonzero in PBW coordinates.
   The degree argument here works in the original algebra and gives zero
   for both sides of the displayed identities under either hook formula.
   https://mathoverflow.net/questions/469530
-/

private abbrev H := Quotient Complex 3
private abbrev W := Equiv.Perm (Fin 3)
private abbrev E := Fin 3 → Nat
private abbrev P := MvPolynomial (Fin 3) Complex
private abbrev x : Fin 3 → H := dot Complex
private abbrev g : W →* H := permutation Complex 3
private abbrev b := HeckePBW.basis Complex 3
private abbrev word := HeckePBW.dotWord Complex 3
private abbrev powers := HeckePBW.wordPowers 3
private abbrev span (m : Nat) := HeckePBW.wordSpan Complex 3 ⊤ m

private def sign (w : W) : Complex := ((Equiv.Perm.sign w : Int) : Complex)

private theorem sign_mul (w v : W) : sign (w * v) = sign w * sign v := by
  simp [sign, Equiv.Perm.sign_mul]

private theorem sign_swap {i j : Fin 3} (h : i ≠ j) : sign (Equiv.swap i j) = -1 := by
  simp [sign, Equiv.Perm.sign_swap h]

private def eSign : H := (6 : Complex)⁻¹ • ∑ w : W, sign w • g w
private def eTriv : H := (6 : Complex)⁻¹ • ∑ w : W, g w
private def hookRC : H :=
  (3 : Complex)⁻¹ • ((1 + g (Equiv.swap 0 1)) * (1 - g (Equiv.swap 0 2)))
private def hookSN : H :=
  (6 : Complex)⁻¹ • ((1 + g (Equiv.swap 0 1)) *
    (2 - (g (Equiv.swap 0 2) + g (Equiv.swap 1 2))))

private theorem eTriv_mul (w : W) : eTriv * g w = eTriv := by
  rw [eTriv, smul_mul_assoc, Finset.sum_mul]
  congr 1
  simp only [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight w) _ _ (fun _ => rfl)

private theorem sign_sq (w : W) : sign w * sign w = 1 := by
  unfold sign
  exact_mod_cast (Int.units_coe_mul_self (Equiv.Perm.sign w))

private theorem mul_eSign (w : W) : g w * eSign = sign w • eSign := by
  have hs : (∑ v : W, sign v • g (w * v)) = sign w • ∑ v : W, sign v • g v := by
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ (fun v => ?_)
    change (sign v • g (w * v)) = sign w • (sign (w * v) • g (w * v))
    rw [smul_smul, sign_mul, ← mul_assoc, sign_sq, one_mul]
  calc
    g w * eSign = (6 : Complex)⁻¹ • ∑ v : W, sign v • g (w * v) := by
      simp only [eSign, mul_smul_comm, Finset.mul_sum, ← map_mul]
    _ = sign w • eSign := by rw [hs, eSign, smul_comm]

private def transport (w : W) (a : E) : E := fun i => a (w.symm i)
private def exp (a : E) : Fin 3 →₀ Nat := Finsupp.equivFunOnFinite.symm a

private theorem exp_transport (w : W) (a : E) :
    (exp a).mapDomain w = exp (transport w a) := by
  ext i
  obtain ⟨j, rfl⟩ := w.surjective i
  rw [Finsupp.mapDomain_apply_of_injective w.injective]
  change a j = a (w.symm (w j))
  rw [w.symm_apply_apply]

private theorem transport_degree (w : W) (a : E) :
    ∑ i, transport w a i = ∑ i, a i :=
  Fintype.sum_equiv w.symm _ _ (fun _ => rfl)

private theorem exp_degree (a : E) : (exp a).degree = ∑ i, a i := by
  rw [Finsupp.degree_eq_sum]
  rfl

private theorem powers_map (w : W) (l : List (Fin 3)) :
    powers (l.map w) = (powers l).mapDomain w := by
  induction l with
  | nil => simp [HeckePBW.wordPowers]
  | cons i l ih =>
    simp only [List.map_cons, HeckePBW.wordPowers, List.sum_cons] at ih ⊢
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih]

private theorem powers_transport (w : W) (l : List (Fin 3)) :
    (powers (l.map w) : E) = transport w (powers l) := by
  rw [powers_map]
  have he : exp (powers l) = powers l := Finsupp.equivFunOnFinite.symm_apply_apply _
  have h := exp_transport w (powers l)
  rw [he] at h
  rw [h]
  rfl

private def exponentWord (a : E) : List (Fin 3) :=
  List.replicate (a 0) 0 ++ List.replicate (a 1) 1 ++ List.replicate (a 2) 2

private theorem exponentWord_length (a : E) :
    (exponentWord a).length = ∑ i, a i := by
  simp [exponentWord, Fin.sum_univ_three, Nat.add_assoc]

private theorem exponentWord_value (a : E) :
    word (exponentWord a) = HeckePBW.ordered Complex 3 a := by
  simp [exponentWord, HeckePBW.dotWord, HeckePBW.ordered, List.ofFn_succ]

private theorem repr_right (u : H) (w : W) (a : E) (v : W) :
    b.repr (u * g w) (a, v * w) = b.repr u (a, v) := by
  classical
  let f (p : E × W) : H →ₗ[Complex] Complex :=
    (Finsupp.lapply p).comp b.repr.toLinearMap
  have he : (f (a, v * w)).comp (LinearMap.mulRight Complex (g w)) = f (a, v) := by
    apply b.ext
    rintro ⟨c, t⟩
    change b.repr (b (c, t) * g w) (a, v * w) = b.repr (b (c, t)) (a, v)
    have hm : b (c, t) * g w = b (c, t * w) := by
      simp only [HeckePBW.basis_apply, HeckePBW.family, mul_assoc, map_mul]
    rw [hm, b.repr_self, b.repr_self]
    simp [Finsupp.single_apply]
  exact LinearMap.congr_fun he u

-- The degree filtration from the PBW supplier is closed under left permutation factors.
private theorem group_mul_mem {m : Nat} {u : H} (hu : u ∈ span m) (w : W) :
    g w * u ∈ span m := by
  obtain ⟨v, rfl⟩ := HeckePBW.word_exists 3 w
  induction v with
  | nil => simpa [HeckePBW.wordPerm] using hu
  | cons i v ih =>
    change g (HeckePBW.adj 3 i * HeckePBW.wordPerm 3 v) * u ∈ span m
    rw [map_mul, mul_assoc, HeckePBW.permutation_adj]
    exact HeckePBW.reflection_mul_mem_wordSpan Complex 3 ⊤ m i trivial ih

private theorem dot_mul_mem {m : Nat} {u : H} (hu : u ∈ span m) (i : Fin 3) :
    x i * u ∈ span (m + 1) := by
  have hle : span m ≤ (span (m + 1)).comap (LinearMap.mulLeft Complex (x i)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l, w, hl, -, rfl⟩
    change x i * (word l * g w) ∈ span (m + 1)
    rw [← mul_assoc]
    exact HeckePBW.mem_wordSpan Complex 3 ⊤ (m + 1) (i :: l) w (by simpa using hl) trivial
  exact hle hu

private theorem span_mono {m n : Nat} (h : m ≤ n) : span m ≤ span n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l, w, hl, -, rfl⟩
  exact HeckePBW.mem_wordSpan Complex 3 ⊤ n l w (hl.trans h) trivial

private theorem mem_span_of_repr (u : H) (m : Nat)
    (hu : ∀ a w, m < ∑ i, a i → b.repr u (a, w) = 0) : u ∈ span m := by
  classical
  rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  rintro ⟨a, w⟩ hp
  apply Submodule.smul_mem
  have hl : ∑ i, a i ≤ m := by
    by_contra! h
    exact (Finsupp.mem_support_iff.mp hp) (hu a w h)
  rw [HeckePBW.basis_apply, HeckePBW.family, ← exponentWord_value]
  exact HeckePBW.mem_wordSpan Complex 3 ⊤ m (exponentWord a) w
    (by rwa [exponentWord_length]) trivial

-- At the filtration boundary, the correction terms have zero PBW coordinate.
private theorem repr_left {m : Nat} {u : H} (hu : u ∈ span m)
    (w : W) (a : E) (t : W) (ha : ∑ i, a i = m) :
    b.repr (g w * u) (transport w a, w * t) = b.repr u (a, t) := by
  classical
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, v, hl, -, rfl⟩ := hu
    let r : W := t * v⁻¹
    have ht : t = r * v := by simp [r, mul_assoc]
    rw [ht]
    simp only [← mul_assoc]
    rw [repr_right, repr_right]
    obtain ⟨s, hs⟩ := HeckePBW.word_exists 3 w
    have h := HeckePBW.cross_leading_coeff Complex 3 b (HeckePBW.basis_apply Complex 3)
      ⊤ s (fun _ _ => trivial) l (transport w a, w * r)
      (by simpa only [transport_degree, ha] using hl)
    rw [hs] at h
    have hword : HeckePBW.dotWord Complex 3 l = HeckePBW.basis Complex 3 (powers l, 1) := by
      simp [HeckePBW.dotWord_ordered, HeckePBW.basis_apply, HeckePBW.family]
    rw [h, ← HeckePBW.basis_apply, hword, b.repr_self, b.repr_self]
    simp only [powers_transport, Finsupp.single_apply, Prod.mk.injEq]
    have he : transport w (powers l) = transport w a ↔ (powers l : E) = a := by
      refine ⟨fun h => funext (fun i => ?_), congrArg (transport w)⟩
      simpa [transport] using congrFun h (w i)
    have hg : w = w * r ↔ (1 : W) = r :=
      ⟨fun h => mul_left_cancel ((mul_one w).trans h), fun h => by rw [← h, mul_one]⟩
    simp only [he, hg]
  | zero => simp
  | add u v _ _ hu hv => simp [mul_add, hu, hv]
  | smul c u _ hu => simp [hu]

private def fiber (u : H) : P :=
  AddMonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (fun d : Fin 3 →₀ Nat => ((d : E), (1 : W))) (b.repr u)
      (fun _ _ _ _ h => Finsupp.ext (congrFun (congrArg Prod.fst h))))

private theorem fiber_coeff (u : H) (a : E) :
    (fiber u).coeff (exp a) = b.repr u (a, 1) := by
  change b.repr u ((exp a : E), 1) = _
  rfl

private theorem corner_coeff (u : H) (a : E) (w : W) :
    b.repr (eSign * u * eTriv) (a, w) =
      (fiber (eSign * u * eTriv)).coeff (exp a) := by
  rw [fiber_coeff]
  have h := repr_right (eSign * u * eTriv) w a 1
  rwa [one_mul, mul_assoc (eSign * u), eTriv_mul] at h

private theorem fiber_bound (u : H) (m : Nat) (hu : u ∈ span m) :
    (fiber u).totalDegree ≤ m := by
  apply Finset.sup_le
  intro d hd
  have he : exp (d : E) = d := Finsupp.equivFunOnFinite.symm_apply_apply _
  change d.degree ≤ m
  rw [← he, exp_degree]
  by_contra! h
  have hz := HeckePBW.repr_wordSpan_zero Complex 3 b (HeckePBW.basis_apply Complex 3)
    ⊤ m hu ((d : E), 1) (Or.inl h)
  exact (MvPolynomial.mem_support_iff.mp hd) (by rw [← he, fiber_coeff, hz])

private theorem corner_in_top_span (u : H) :
    eSign * u * eTriv ∈ span (fiber (eSign * u * eTriv)).totalDegree := by
  apply mem_span_of_repr
  intro a w h
  rw [corner_coeff]
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  rwa [← Finsupp.degree_apply, exp_degree]

private theorem corner_top_coeff (u : H) (w : W) (a : E)
    (ha : ∑ i, a i = (fiber (eSign * u * eTriv)).totalDegree) :
    (fiber (eSign * u * eTriv)).coeff (exp (transport w a)) =
      sign w • (fiber (eSign * u * eTriv)).coeff (exp a) := by
  have h := repr_left (corner_in_top_span u) w a 1 ha
  rw [mul_one, ← mul_assoc, ← mul_assoc, mul_eSign, smul_mul_assoc, smul_mul_assoc,
    map_smul, Finsupp.smul_apply, corner_coeff, corner_coeff] at h
  rw [← h, smul_smul, sign_sq, one_smul]

private theorem corner_alternating (u : H) (w : W) :
    let D := fiber (eSign * u * eTriv)
    let top := MvPolynomial.homogeneousComponent D.totalDegree D
    MvPolynomial.rename (fun i => w i) top = sign w • top := by
  dsimp only
  let D := fiber (eSign * u * eTriv)
  let top := MvPolynomial.homogeneousComponent D.totalDegree D
  apply MvPolynomial.ext
  intro d
  let a : E := fun i => d (w i)
  have hd : d = exp (transport w a) := by
    ext i
    change d i = d (w (w.symm i))
    rw [w.apply_symm_apply]
  rw [hd, ← exp_transport,
    MvPolynomial.coeff_rename_mapDomain (fun i => w i) w.injective,
    MvPolynomial.coeff_smul, exp_transport]
  change top.coeff (exp a) = sign w • top.coeff (exp (transport w a))
  simp only [top, MvPolynomial.coeff_homogeneousComponent, exp_degree, transport_degree]
  split_ifs with h
  · rw [corner_top_coeff u w a h, smul_smul, sign_sq, one_smul]
  · simp

private theorem top_degree_ge_three (D : P) (hD : D ≠ 0)
    (alt : ∀ w : W,
      MvPolynomial.rename (fun i => w i) (MvPolynomial.homogeneousComponent D.totalDegree D) =
        sign w • MvPolynomial.homogeneousComponent D.totalDegree D) :
    3 ≤ D.totalDegree := by
  classical
  obtain ⟨d, hd, hm⟩ := Finset.exists_mem_eq_sup D.support
    (MvPolynomial.support_nonempty.mpr hD) (fun d => d.degree)
  change D.totalDegree = d.degree at hm
  let a : E := d
  have he : exp a = d := Finsupp.equivFunOnFinite.symm_apply_apply _
  let top := MvPolynomial.homogeneousComponent D.totalDegree D
  have hn : top.coeff (exp a) ≠ 0 := by
    rw [he, MvPolynomial.coeff_homogeneousComponent, ← hm, ite_eq_left rfl]
    exact MvPolynomial.mem_support_iff.mp hd
  have hdist (i j : Fin 3) (hij : i ≠ j) : a i ≠ a j := by
    intro h
    let w : W := Equiv.swap i j
    have ht : transport w a = a := by
      funext k
      change a ((Equiv.swap i j).symm k) = a k
      rw [Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs with hki hkj
      · rw [hki, h]
      · rw [hkj, h]
      · rfl
    have hc := congrArg (fun p : P => p.coeff (exp a)) (alt w)
    change (MvPolynomial.rename (fun i => w i) top).coeff (exp a) =
      (sign w • top).coeff (exp a) at hc
    have hmap : (exp a).mapDomain w = exp a := (exp_transport w a).trans (congrArg exp ht)
    rw [← hmap, MvPolynomial.coeff_rename_mapDomain (fun i => w i) w.injective,
      hmap, MvPolynomial.coeff_smul, sign_swap hij, neg_one_smul] at hc
    apply hn
    linear_combination (1 / 2 : Complex) * hc
  have h01 := hdist 0 1 (by decide)
  have h02 := hdist 0 2 (by decide)
  have h12 := hdist 1 2 (by decide)
  rw [hm, ← he, exp_degree, Fin.sum_univ_three]
  omega

private theorem corner_zero {u : H} (hu : eSign * u * eTriv ∈ span 2) :
    eSign * u * eTriv = 0 := by
  have hD : fiber (eSign * u * eTriv) = 0 := by
    by_contra hn
    have hlo := top_degree_ge_three _ hn (corner_alternating u)
    have hhi := fiber_bound _ 2 hu
    omega
  apply b.repr.injective
  ext ⟨a, w⟩
  simp [corner_coeff, hD]

private theorem group_mem (w : W) : g w ∈ span 0 := by
  simpa [HeckePBW.dotWord] using
    HeckePBW.mem_wordSpan Complex 3 ⊤ 0 [] w (by simp) trivial

private theorem group_algebra_mul {u v : H} {m : Nat}
    (hu : u ∈ span 0) (hv : v ∈ span m) : u * v ∈ span m := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, w, hl, -, rfl⟩ := hu
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simpa [he, HeckePBW.dotWord] using group_mul_mem hv w
  | zero => simp
  | add u v _ _ hu hv => simpa only [add_mul] using (span m).add_mem hu hv
  | smul c u _ hu => simpa only [smul_mul_assoc] using (span m).smul_mem c hu

private theorem eSign_mem : eSign ∈ span 0 :=
  (span 0).smul_mem _ (Submodule.sum_mem _ fun w _ => (span 0).smul_mem _ (group_mem w))

private theorem eTriv_mem : eTriv ∈ span 0 :=
  (span 0).smul_mem _ (Submodule.sum_mem _ fun w _ => group_mem w)

private theorem hook_mem (eHook : H) (h : eHook = hookRC ∨ eHook = hookSN) :
    eHook ∈ span 0 := by
  have h1 : (1 : H) ∈ span 0 := by simpa using group_mem 1
  have h2 : (2 : H) ∈ span 0 := by simpa [one_add_one_eq_two] using (span 0).add_mem h1 h1
  rcases h with rfl | rfl
  · exact (span 0).smul_mem _
      (group_algebra_mul ((span 0).add_mem h1 (group_mem _)) ((span 0).sub_mem h1 (group_mem _)))
  · exact (span 0).smul_mem _
      (group_algebra_mul ((span 0).add_mem h1 (group_mem _))
        ((span 0).sub_mem h2 ((span 0).add_mem (group_mem _) (group_mem _))))

private theorem dot_dot_corner (i j : Fin 3) : eSign * (x i * x j) * eTriv = 0 := by
  apply corner_zero
  simpa only [mul_assoc] using
    group_algebra_mul eSign_mem (dot_mul_mem (dot_mul_mem eTriv_mem j) i)

private theorem dot_hook_dot_corner (eHook : H) (h : eHook = hookRC ∨ eHook = hookSN)
    (i j : Fin 3) : eSign * x i * eHook * x j * eTriv = 0 := by
  have hz : eSign * (x i * eHook * x j) * eTriv = 0 := by
    apply corner_zero
    simpa only [mul_assoc] using group_algebra_mul eSign_mem
      (dot_mul_mem (group_algebra_mul (hook_mem eHook h) (dot_mul_mem eTriv_mem j)) i)
  simpa only [mul_assoc] using hz

private theorem examples (eHook : H) (h : eHook = hookRC ∨ eHook = hookSN) :
    eSign * x 0 * eHook * x 0 * eTriv = 0 ∧
    -(eSign * (x 0 * x 1) * eTriv) = 0 ∧
    eSign * x 0 * eHook * x 1 * eTriv = 0 ∧
    eSign * (x 0 ^ 2 + x 0 * x 1) * eTriv = 0 ∧
    eSign * x 0 * eTriv = 0 := by
  refine ⟨dot_hook_dot_corner eHook h 0 0, by rw [dot_dot_corner, neg_zero],
    dot_hook_dot_corner eHook h 0 1, ?_, ?_⟩
  · rw [pow_two, mul_add, add_mul, dot_dot_corner, dot_dot_corner, add_zero]
  · apply corner_zero
    rw [mul_assoc]
    exact span_mono (by decide : 1 ≤ 2)
      (group_algebra_mul eSign_mem (dot_mul_mem eTriv_mem 0))

end
end ThreeStrandCorner

theorem ThreeStrandExamplesVanish : (
let presentation := DegenerateAffineHeckeAlgebra.{0} 3
let H := RingCon.Quotient (TwoSidedIdeal.ringCon presentation.1)
let q := presentation.2.1
let x : Fin 3 → H := fun i => q (FreeAlgebra.ι Complex (Sum.inl i))
let s : Fin (3 - 1) → H := fun i => q (FreeAlgebra.ι Complex (Sum.inr i))
let lo : Fin (3 - 1) → Fin 3 :=
  fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩
let hi : Fin (3 - 1) → Fin 3 :=
  fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
∃ groupImage : MonoidHom (Equiv.Perm (Fin 3)) H,
  (∀ i : Fin (3 - 1), groupImage (Equiv.swap (lo i) (hi i)) = s i) ∧
  ∃ b : Module.Basis ((Fin 3 → Nat) × Equiv.Perm (Fin 3)) Complex H,
    (∀ (a : Fin 3 → Nat) (w : Equiv.Perm (Fin 3)),
      b (a, w) = List.prod (List.ofFn (fun i => x i ^ a i)) * groupImage w) ∧
    let sign : Equiv.Perm (Fin 3) → Complex :=
      fun w => ((Equiv.Perm.sign w : Int) : Complex)
    let eSign : H := (6 : Complex)⁻¹ •
      Finset.univ.sum (fun w => sign w • groupImage w)
    let eTriv : H := (6 : Complex)⁻¹ • Finset.univ.sum (fun w => groupImage w)
    let t12 := groupImage (Equiv.swap (0 : Fin 3) 1)
    let t13 := groupImage (Equiv.swap (0 : Fin 3) 2)
    let t23 := groupImage (Equiv.swap (1 : Fin 3) 2)
    let hookRC : H := (3 : Complex)⁻¹ • ((1 + t12) * (1 - t13))
    let hookSN : H := (6 : Complex)⁻¹ • ((1 + t12) * (2 - (t13 + t23)))
    (∀ u : H,
      ∃ D : MvPolynomial (Fin 3) Complex,
        (∀ (a : Fin 3 → Nat) (w : Equiv.Perm (Fin 3)),
          b.repr (eSign * u * eTriv) (a, w) =
            AddMonoidAlgebra.coeff D (Finsupp.equivFunOnFinite.symm a)) ∧
        (D ≠ 0 →
          3 ≤ MvPolynomial.totalDegree D ∧
          let leading := MvPolynomial.homogeneousComponent (MvPolynomial.totalDegree D) D
          ∀ w : Equiv.Perm (Fin 3), MvPolynomial.rename (fun i => w i) leading = sign w • leading)) ∧
    (∀ eHook : H, eHook = hookRC ∨ eHook = hookSN →
      eSign * x 0 * eHook * x 0 * eTriv = 0 ∧
      -(eSign * (x 0 * x 1) * eTriv) = 0 ∧
      eSign * x 0 * eHook * x 1 * eTriv = 0 ∧
      eSign * (x 0 ^ 2 + x 0 * x 1) * eTriv = 0 ∧
      eSign * x 0 * eTriv = 0)
) :=
(by
  refine ⟨ThreeStrandCorner.g,
    DegenerateAffineHeckeAlgebra.permutation_adjacent Complex 3,
    ThreeStrandCorner.b, fun a w => HeckePBW.basis_apply Complex 3 (a, w), ?_⟩
  refine ⟨?_, ThreeStrandCorner.examples⟩
  intro u
  change ThreeStrandCorner.H at u
  refine ⟨ThreeStrandCorner.fiber (ThreeStrandCorner.eSign * u * ThreeStrandCorner.eTriv),
    ThreeStrandCorner.corner_coeff u, fun h => ⟨?_, ThreeStrandCorner.corner_alternating u⟩⟩
  exact ThreeStrandCorner.top_degree_ge_three _ h (ThreeStrandCorner.corner_alternating u))

#print axioms ThreeStrandExamplesVanish
