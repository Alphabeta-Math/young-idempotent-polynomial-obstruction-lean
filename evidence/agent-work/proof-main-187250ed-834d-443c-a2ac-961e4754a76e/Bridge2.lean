import Proofs.CoinvariantModel
import Proofs.CyclicCommutantSpanning
import Proofs.SeminormalTableauProjector
import Mathlib.Tactic.NoncommRing

namespace SeminormalCertificate

noncomputable section

set_option maxHeartbeats 2000000

private abbrev Perm (n : Nat) := Equiv.Perm (Fin n)
private abbrev K (n : Nat) := MonoidAlgebra Complex (Perm n)
private def term {n : Nat} (w : Perm n) : K n := MonoidAlgebra.single w 1
private def trans {n : Nat} (i j : Fin n) : K n := term (Equiv.swap i j)
private def embed (n : Nat) := Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := n))
private def extend (n : Nat) := MonoidAlgebra.mapDomainAlgHom Complex Complex (embed n)
private def A : K 4 :=
  ∑ w : Perm 3, ((Equiv.Perm.sign w).val : Complex) • term (embed 3 w)
private def B : K 4 := ∑ w : Perm 3, term (embed 3 w)
private def J3 : K 4 := trans 0 2 + trans 1 2
private def J4 : K 4 := trans 0 3 + trans 1 3 + trans 2 3

private abbrev Cell := Nat × Nat
private def content (c : Cell) : Int := (Int.ofNat c.2) - (Int.ofNat c.1)

private def otherContentSet (n : Nat) (cellAt : Fin (n + 1) → Cell) : Finset Int :=
  let cells := Finset.image (fun i : Fin n => cellAt (Fin.castSucc i)) Finset.univ
  let candidates :=
    insert (0, 0) (Finset.image (fun cell : Cell => (cell.1, Nat.succ cell.2)) cells ∪
      Finset.image (fun cell : Cell => (Nat.succ cell.1, cell.2)) cells)
  let addable := Finset.image content (Finset.filter (fun cell : Cell =>
    cell ∉ cells ∧
      (cell.1 = 0 ∨ (cell.1 - 1, cell.2) ∈ cells) ∧
      (cell.2 = 0 ∨ (cell.1, cell.2 - 1) ∈ cells)) candidates)
  Finset.filter (fun c => c ≠ content (cellAt (Fin.last n))) addable

private def otherContents (n : Nat) (cellAt : Fin (n + 1) → Cell) : List Int :=
  (otherContentSet n cellAt).sort (fun a b => a ≤ b)

private abbrev initialCells {n : Nat} (f : Fin (n + 1) → Cell) : Fin n → Cell :=
  fun i => f (Fin.castSucc i)

private def jucys (n : Nat) : K (n + 1) :=
  ∑ i : Fin n, trans (Fin.castSucc i) (Fin.last n)

private noncomputable def projectorAt : (k : Nat) → (Fin (k + 1) → Cell) → K (k + 1)
  | 0, _ => 1
  | k + 1, cellAt =>
    extend (k + 1) (projectorAt k (initialCells cellAt)) *
      ((otherContents (k + 1) cellAt).map (fun c : Int =>
        ((Int.cast (content (cellAt (Fin.last (k + 1))) - c) : Complex)⁻¹) •
        (jucys (k + 1) - algebraMap Complex (K (k + 2)) (Int.cast c)))).prod

private theorem projector_unfold (d : {μ : YoungDiagram // YoungDiagram.card μ = 4})
    (U : {t : StandardYoungTableau.1 4 d // StandardYoungTableau.2.1 4 d t}) :
    SeminormalTableauProjector 4 (by decide) d U =
    projectorAt 3 (fun i => (Equiv.symm (Subtype.val U) i).val) := rfl

private def tCells : Fin 4 → Cell := ![(0, 0), (1, 0), (2, 0), (0, 1)]
private def rCells : Fin 4 → Cell := ![(0, 0), (0, 1), (0, 2), (1, 0)]
private def sCells : Fin 4 → Cell := ![(0, 0), (0, 1), (1, 0), (1, 1)]

private theorem listsT :
    otherContents 1 (initialCells (initialCells tCells)) = [1] ∧
    otherContents 2 (initialCells tCells) = [1] ∧
    otherContents 3 tCells = [-3] ∧
    content ((initialCells (initialCells tCells)) (Fin.last 1)) = -1 ∧
    content ((initialCells tCells) (Fin.last 2)) = -2 ∧ content (tCells (Fin.last 3)) = 1 := by
  decide +kernel

private theorem listsR :
    otherContents 1 (initialCells (initialCells rCells)) = [-1] ∧
    otherContents 2 (initialCells rCells) = [-1] ∧
    otherContents 3 rCells = [3] ∧
    content ((initialCells (initialCells rCells)) (Fin.last 1)) = 1 ∧
    content ((initialCells rCells) (Fin.last 2)) = 2 ∧ content (rCells (Fin.last 3)) = -1 := by
  decide +kernel

private theorem listsS :
    otherContents 1 (initialCells (initialCells sCells)) = [-1] ∧
    otherContents 2 (initialCells sCells) = [2] ∧
    otherContents 3 sCells = [-2, 2] ∧
    content ((initialCells (initialCells sCells)) (Fin.last 1)) = 1 ∧
    content ((initialCells sCells) (Fin.last 2)) = -1 ∧ content (sCells (Fin.last 3)) = 0 := by
  have h1 : otherContentSet 1 (initialCells (initialCells sCells)) = {-1} := by decide +kernel
  have h2 : otherContentSet 2 (initialCells sCells) = {2} := by decide +kernel
  have h3 : otherContentSet 3 sCells = {-2, 2} := by decide +kernel
  refine ⟨by simp [otherContents, h1], by simp [otherContents, h2], ?_, rfl, rfl, rfl⟩
  rw [otherContents, h3, Finset.sort_insert]
  · simp
  · simp
  · decide

private theorem embed_swap {n : Nat} (i j : Fin n) :
    embed n (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  ext x
  rw [Equiv.Perm.viaEmbeddingHom_apply]
  by_cases hx : x ∈ Set.range (Fin.castSuccEmb (n := n))
  · obtain ⟨k, rfl⟩ := hx
    rw [Equiv.Perm.viaEmbedding_apply]
    change (Equiv.swap i j k).castSucc = Equiv.swap i.castSucc j.castSucc k.castSucc
    by_cases hi : k = i <;> by_cases hj : k = j <;>
      simp [Equiv.swap_apply_def, Fin.castSucc_inj, hi, hj]
  · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hx]
    have hi : x ≠ i.castSucc := fun h => hx ⟨i, h.symm⟩
    have hj : x ≠ j.castSucc := fun h => hx ⟨j, h.symm⟩
    simp [Equiv.swap_apply_def, hi, hj]

private theorem extend_trans {n : Nat} (i j : Fin n) :
    extend n (trans i j) = trans i.castSucc j.castSucc := by
  change MonoidAlgebra.mapDomain (embed n) (MonoidAlgebra.single (Equiv.swap i j) 1) =
    MonoidAlgebra.single (Equiv.swap i.castSucc j.castSucc) 1
  rw [MonoidAlgebra.mapDomain_single, embed_swap]

private theorem jucys1 : jucys 1 = trans 0 1 := by
  simp [jucys, Fin.sum_univ_one]
private theorem jucys2 : jucys 2 = trans 0 2 + trans 1 2 := by
  simp [jucys, Fin.sum_univ_two]
private theorem jucys3 : jucys 3 = J4 := by
  simp [jucys, Fin.sum_univ_three, J4]

private theorem perms3 :
    (Finset.univ : Finset (Perm 3)) =
      {1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1,
        Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 1 2} := by
  have h1 : otherContentSet 1 (initialCells (initialCells sCells)) = {-1} := by decide +kernel
  have h2 : otherContentSet 2 (initialCells sCells) = {2} := by decide +kernel
  have h3 : otherContentSet 3 sCells = {-2, 2} := by decide +kernel
  refine ⟨by simp [otherContents, h1], by simp [otherContents, h2], ?_, rfl, rfl, rfl⟩
  rw [otherContents, h3, Finset.sort_insert]
  · simp
  · simp
  · decide

private theorem embed_swap3 (i j : Fin 3) :
    embed 3 (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  exact embed_swap _ _

private theorem term_mul {n : Nat} (a b : Perm n) : term a * term b = term (a * b) := by
  simp only [term, MonoidAlgebra.single_mul_single, one_mul]

private theorem term_one {n : Nat} : term (1 : Perm n) = 1 := by
  exact MonoidAlgebra.one_def.symm

private theorem signed_sum : A = (1 - trans 0 1) * (2 - J3) := by
  unfold A
  rw [perms3, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel)]
  simp (config := { decide := true }) only [Finset.sum_singleton,
    map_one, map_mul, embed_swap3, Equiv.Perm.sign_swap, Units.val_mul, Units.val_neg,
    Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg, neg_one_smul,
    one_smul, term_one, ← term_mul]
  unfold trans J3
  noncomm_ring

private theorem trivial_sum : B = (1 + trans 0 1) * (2 + J3) := by
  unfold B
  rw [perms3, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel)]
  simp (config := { decide := true }) only [Finset.sum_singleton,
    map_one, map_mul, embed_swap3, term_one, ← term_mul]
  unfold trans J3
  noncomm_ring

-- (16): specialize the checked recursion, which follows Alphabeta Math
-- steps 1.1 and 1.3. The finite lists witness each competing content;
-- the six-term parabolic expansions above give its normalized prefixes.
private theorem specializeT :
    projectorAt 3 tCells = ((1 / 6 : Complex) • A) * ((1 / 4 : Complex) • (J4 + 3)) := by
  obtain ⟨h1,h2,h3,c1,c2,c3⟩ := listsT
  simp only [projectorAt, h1,h2,h3,c1,c2,c3, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, map_one, one_mul, map_mul, map_smul,
    map_add, map_sub, map_intCast, jucys1, jucys2, jucys3, extend_trans,
    signed_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  norm_num
  congr 1 <;> noncomm_ring

private theorem specializeR :
    projectorAt 3 rCells = ((1 / 6 : Complex) • B) * ((1 / 4 : Complex) • (3 - J4)) := by
  obtain ⟨h1,h2,h3,c1,c2,c3⟩ := listsR
  simp only [projectorAt, h1,h2,h3,c1,c2,c3, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, map_one, one_mul, map_mul, map_smul,
    map_add, map_sub, map_intCast, jucys1, jucys2, jucys3, extend_trans,
    trivial_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  norm_num
  congr 1 <;> noncomm_ring

private theorem specializeS :
    projectorAt 3 sCells = (1 / 24 : Complex) • ((1 + trans 0 1) * (2 - J3) * (4 - J4 ^ 2)) := by
  obtain ⟨h1,h2,h3,c1,c2,c3⟩ := listsS
  simp only [projectorAt, h1,h2,h3,c1,c2,c3, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, map_one, one_mul, map_mul, map_smul,
    map_add, map_sub, map_intCast, jucys1, jucys2, jucys3, extend_trans,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  norm_num
  congr 1 <;> noncomm_ring

end

end SeminormalCertificate
namespace SeminormalCertificate

open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

private abbrev Column := CoinvariantModel.Column
private abbrev Columns := CoinvariantModel.ColumnMatrix
private abbrev Mat := Matrix (Fin 24) (Fin 24) ℤ
private abbrev mat : Columns → Mat := CoinvariantModel.matrix

private def cadd (A B : Columns) : Columns := fun j => A j ++ B j
private def scale (c : ℤ) (xs : Column) : Column := xs.map fun (k, d) => (k, c * d)
private def cscale (c : ℤ) (A : Columns) : Columns := fun j => scale c (A j)
private def cmul (A B : Columns) : Columns := fun j =>
  (B j).flatMap fun (k, c) => scale c (A k)
private def cone : Columns := fun j => [(j, 1)]
private def cpow (A : Columns) : Nat → Columns
  | 0 => cone
  | n + 1 => cmul (cpow A n) A

private def applyColumn (v : Fin 24 → ℤ) : Column → ℤ
  | [] => 0
  | (i, c) :: xs => c * v i + applyColumn v xs

private theorem apply_append (v : Fin 24 → ℤ) (xs ys : Column) :
    applyColumn v (xs ++ ys) = applyColumn v xs + applyColumn v ys := by
  induction xs with
  | nil => simp [applyColumn]
  | cons p xs ih => obtain ⟨j, c⟩ := p; simp [applyColumn, ih, add_assoc]

private theorem apply_scale (v : Fin 24 → ℤ) (c : ℤ) (xs : Column) :
    applyColumn v (scale c xs) = c * applyColumn v xs := by
  induction xs with
  | nil => simp [scale, applyColumn]
  | cons p xs ih => obtain ⟨j, d⟩ := p; simp [scale, applyColumn, ← ih, mul_add, mul_assoc]

private theorem apply_flatMap (v : Fin 24 → ℤ) (A : Columns) (xs : Column) :
    applyColumn v (xs.flatMap fun (k,c) => scale c (A k)) =
      applyColumn (fun k => applyColumn v (A k)) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j, c⟩ := p
    simp only [List.flatMap_cons, apply_append, apply_scale, ih, applyColumn]

private theorem coefficients_eq (xs : Column) (i : Fin 24) :
    CoinvariantModel.coefficients xs i = applyColumn (fun j => if i = j then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,c⟩ := p
    change c • (if i = k then 1 else 0 : ℤ) + CoinvariantModel.coefficients xs i =
      c * (if i = k then 1 else 0) + applyColumn _ xs
    rw [zsmul_eq_mul, ih]
    rfl

private theorem apply_sum (v : Fin 24 → ℤ) (xs : Column) :
    applyColumn v xs = ∑ j, CoinvariantModel.coefficients xs j * v j := by
  induction xs with
  | nil => simp [applyColumn, coefficients_eq]
  | cons p xs ih =>
    obtain ⟨i, c⟩ := p
    simp only [coefficients_eq] at *
    simp only [applyColumn, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, mul_one]

private theorem mat_add (A B : Columns) : mat (cadd A B) = mat A + mat B := by
  ext i j
  exact (by simp only [CoinvariantModel.matrix, cadd, coefficients_eq, apply_append, Matrix.add_apply])

private theorem mat_scale (c : ℤ) (A : Columns) : mat (cscale c A) = c • mat A := by
  ext i j
  simp only [CoinvariantModel.matrix, cscale, coefficients_eq, apply_scale, Matrix.smul_apply,
    zsmul_eq_mul, Int.cast_id]

private theorem mat_mul (A B : Columns) : mat (cmul A B) = mat A * mat B := by
  ext i j
  change CoinvariantModel.coefficients (cmul A B j) i = _
  rw [coefficients_eq, cmul, apply_flatMap, apply_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [← coefficients_eq]
    exact mul_comm _ _

private theorem mat_one : mat cone = 1 := by
  ext i j
  simp [CoinvariantModel.matrix, coefficients_eq, cone, applyColumn, Matrix.one_apply]

private theorem mat_pow (A : Columns) (n : Nat) : mat (cpow A n) = mat A ^ n := by
  induction n with
  | zero => simp [cpow, mat_one]
  | succ n h => rw [cpow, mat_mul, h, pow_succ]

private abbrev C := CoinvariantModel.reflectionColumn
private abbrev D := CoinvariantModel.dotColumn
private def c13 := cmul (cmul (C 0) (C 1)) (C 0)
private def c24 := cmul (cmul (C 1) (C 2)) (C 1)
private def c14 := cmul (cmul (C 0) c24) (C 0)
private def cJ3 := cadd c13 (C 1)
private def cJ4 := cadd (cadd c14 c24) (C 2)

private def cT := cmul (cmul (cadd cone (cscale (-1) (C 0)))
  (cadd (cscale 2 cone) (cscale (-1) cJ3))) (cadd cJ4 (cscale 3 cone))
private def cR := cmul (cmul (cadd cone (C 0)) (cadd (cscale 2 cone) cJ3))
  (cadd (cscale 3 cone) (cscale (-1) cJ4))
private def cS := cmul (cmul (cadd cone (C 0)) (cadd (cscale 2 cone) (cscale (-1) cJ3)))
  (cadd (cscale 4 cone) (cscale (-1) (cpow cJ4 2)))

private abbrev Exp := Fin 2 × Fin 3 × Fin 4

private def cMonomial (a : Exp) : Columns :=
  cmul (cmul (cpow (D 1) a.1.val) (cpow (D 2) a.2.1.val)) (cpow (D 3) a.2.2.val)

private def cSandwich (a : Exp) : Columns := cmul (cmul cT (cMonomial a)) cR
private def cTarget : Columns := cmul (cmul (cmul (cmul cT (D 0)) cS) (D 0)) cR

private def rowIndex : Fin 5 → Fin 24 := ![0, 0, 0, 1, 1]
private def colIndex : Fin 5 → Fin 24 := ![1, 2, 3, 1, 2]

private def rowsInt (a : Exp) (j : Fin 5) : ℤ :=
  if a.1 = 1 ∧ a.2.1 = 2 then
    ![![144, -96, 0, 384, -192], ![0, -24, 0, 144, -240],
      ![-24, 0, 0, -144, 0], ![-36, 24, -6, -216, 144]] a.2.2 j
  else 0

-- (17) and (18): perform only the selected column computations from §3.3.
-- mat_mul gives sparse composition exactly the matrix multiplication order.
-- Both minus signs from x₁ cancel, and the denominators are 24² and 24³.
private theorem row_check (a : Exp) (j : Fin 5) :
    mat (cSandwich a) (rowIndex j) (colIndex j) = rowsInt a j := by
  obtain ⟨a,b,c⟩ := a
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> decide +kernel

private def targetInt : Fin 5 → ℤ := ![576, -576, 0, 1152, -1152]

private theorem target_check (j : Fin 5) :
    mat cTarget (rowIndex j) (colIndex j) = targetInt j := by
  fin_cases j <;> decide +kernel

end SeminormalCertificate
namespace SeminormalCertificate

noncomputable section

private abbrev V := CoinvariantModel.V
private abbrev EndV := Module.End Complex V
private abbrev MatC := Matrix (Fin 24) (Fin 24) Complex
private abbrev castMat (M : Mat) : MatC := CoinvariantModel.complexMatrix M

private theorem neg_swap_word : Equiv.swap (0 : Fin 4) 2 =
    CoinvariantModel.swap 0 * CoinvariantModel.swap 1 * CoinvariantModel.swap 0 := by
  decide +kernel

private theorem swap24_word : Equiv.swap (1 : Fin 4) 3 =
    CoinvariantModel.swap 1 * CoinvariantModel.swap 2 * CoinvariantModel.swap 1 := by
  decide +kernel

private theorem swap14_word : Equiv.swap (0 : Fin 4) 3 =
    CoinvariantModel.swap 0 * Equiv.swap 1 3 * CoinvariantModel.swap 0 := by
  decide +kernel

private theorem dot_coords (i : Fin 4) :
    (Matrix.toLinAlgEquiv CoinvariantModel.basis).symm
        (LinearMap.mulLeft Complex (CoinvariantModel.u i)) = castMat (mat (D i)) :=
  (AlgEquiv.symm_apply_eq _).2 (CoinvariantModel.dot_action i).symm

private theorem reflection_coords (i : Fin 3) :
    (Matrix.toLinAlgEquiv CoinvariantModel.basis).symm (CoinvariantModel.quotientTau i) =
      castMat (mat (C i)) :=
  (AlgEquiv.symm_apply_eq _).2 (CoinvariantModel.reflection_action i).symm

-- The coordinates in Lemma 2 are forced by the endpoint's two action
-- equations. Cancel in the polynomial domain before passing to the quotient.
private theorem dd_unique (dd : Fin 3 → Module.End Complex CoinvariantModel.P)
    (h : ∀ i f, CoinvariantModel.gap i * dd i f = f - CoinvariantModel.σ i f)
    (i : Fin 3) (f : CoinvariantModel.P) : dd i f = CoinvariantModel.divided i f := by
  have hne : CoinvariantModel.gap i ≠ 0 := by
    intro hz
    have he := MvPolynomial.X_injective (sub_eq_zero.mp hz)
    exact (show Fin.castSucc i ≠ Fin.succ i by
      intro e
      have := congrArg Fin.val e
      simp at this) he
  exact mul_left_cancel₀ hne ((h i f).trans (CoinvariantModel.divided_spec i f).symm)

private theorem lifted_word (φ : K 4 →ₐ[Complex] MatC) (w₁ w₂ : Perm 4) :
    φ (term (w₁ * w₂)) = φ (term w₁) * φ (term w₂) := by
  rw [← term_mul, map_mul]

private theorem jucys_coords (φ : K 4 →ₐ[Complex] MatC)
    (h : ∀ i, φ (term (CoinvariantModel.swap i)) = castMat (mat (C i))) :
    φ (trans 0 1) = castMat (mat (C 0)) ∧
    φ J3 = castMat (mat cJ3) ∧ φ J4 = castMat (mat cJ4) := by
  have h13 : φ (trans 0 2) = castMat (mat c13) := by
    unfold trans c13
    simp only [neg_swap_word, lifted_word, h, mat_mul, castMat, CoinvariantModel.complexMatrix, map_mul]
  have h24 : φ (trans 1 3) = castMat (mat c24) := by
    unfold trans c24
    simp only [swap24_word, lifted_word, h, mat_mul, castMat, CoinvariantModel.complexMatrix, map_mul]
  have h14 : φ (trans 0 3) = castMat (mat c14) := by
    unfold trans c14
    simp only [swap14_word, lifted_word, h, ← trans, h24, mat_mul,
      castMat, CoinvariantModel.complexMatrix, map_mul]
  refine ⟨h 0, ?_, ?_⟩
  · unfold J3 cJ3
    rw [show (trans 1 2 : K 4) = term (CoinvariantModel.swap 1) by rfl, map_add, h13, h]
    simp only [mat_add, castMat, CoinvariantModel.complexMatrix, map_add]
  · unfold J4 cJ4
    rw [show (trans 2 3 : K 4) = term (CoinvariantModel.swap 2) by rfl,
      map_add, map_add, h14, h24, h]
    simp only [mat_add, castMat, CoinvariantModel.complexMatrix, map_add]

private theorem transfer_add (X Y : Columns) :
    castMat (mat (cadd X Y)) = castMat (mat X) + castMat (mat Y) := by
  simp only [mat_add, castMat, CoinvariantModel.complexMatrix, map_add]

private theorem transfer_mul (X Y : Columns) :
    castMat (mat (cmul X Y)) = castMat (mat X) * castMat (mat Y) := by
  simp only [mat_mul, castMat, CoinvariantModel.complexMatrix, map_mul]

private theorem transfer_pow (X : Columns) (n : Nat) :
    castMat (mat (cpow X n)) = castMat (mat X) ^ n := by
  simp only [mat_pow, castMat, CoinvariantModel.complexMatrix, map_pow]

private theorem transfer_one : castMat (mat cone) = 1 := by
  simp only [mat_one, castMat, CoinvariantModel.complexMatrix, map_one]

private theorem transfer_scale (c : ℤ) (X : Columns) :
    castMat (mat (cscale c X)) = (c : MatC) * castMat (mat X) := by
  simp only [mat_scale, zsmul_eq_mul, castMat, CoinvariantModel.complexMatrix, map_mul, map_intCast]

private theorem image_projects (φ : K 4 →ₐ[Complex] MatC)
    (h : ∀ i, φ (term (CoinvariantModel.swap i)) = castMat (mat (C i))) :
    φ (projectorAt 3 tCells) = (1 / 24 : Complex) • castMat (mat cT) ∧
    φ (projectorAt 3 rCells) = (1 / 24 : Complex) • castMat (mat cR) ∧
    φ (projectorAt 3 sCells) = (1 / 24 : Complex) • castMat (mat cS) := by
  obtain ⟨h1,h3,h4⟩ := jucys_coords φ h
  refine ⟨?_, ?_, ?_⟩
  · rw [specializeT, signed_sum]
    simp only [cT, map_mul, map_smul, map_sub, map_add, map_one, map_ofNat, h1,h3,h4,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      transfer_mul, transfer_add, transfer_scale, transfer_one]
    norm_num
    congr 1 <;> noncomm_ring
  · rw [specializeR, trivial_sum]
    simp only [cR, map_mul, map_smul, map_sub, map_add, map_one, map_ofNat, h1,h3,h4,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      transfer_mul, transfer_add, transfer_scale, transfer_one]
    norm_num
    congr 1 <;> noncomm_ring
  · rw [specializeS]
    simp only [cS, map_mul, map_smul, map_sub, map_add, map_one, map_ofNat, map_pow, h1,h3,h4,
      transfer_mul, transfer_add, transfer_scale, transfer_one, transfer_pow]
    norm_num
    congr 1 <;> noncomm_ring

private def rows : Fin 4 → Fin 5 → Complex :=
  ![![1 / 4, -1 / 6, 0, 2 / 3, -1 / 3],
    ![0, -1 / 24, 0, 1 / 4, -5 / 12],
    ![-1 / 24, 0, 0, -1 / 4, 0],
    ![-1 / 16, 1 / 24, -1 / 96, -3 / 8, 1 / 4]]

private def target : Fin 5 → Complex := ![1 / 24, -1 / 24, 0, 1 / 12, -1 / 12]
private def weights : Fin 5 → Complex := ![-48, -62, 16, 8, 11]

private theorem scaled_row (a : Exp) (j : Fin 5) :
    (1 / 24 : Complex) * (1 / 24) * (rowsInt a j : Complex) =
      (if a.1 = 1 ∧ a.2.1 = 2 then rows a.2.2 else 0) j := by
  by_cases h : a.1 = 1 ∧ a.2.1 = 2
  · simp only [rowsInt, if_pos h]
    generalize a.2.2 = c
    fin_cases c <;> fin_cases j <;> norm_num [rows, Matrix.cons_val_zero, Matrix.cons_val_succ]
  · simp [rowsInt, h]

private theorem scaled_target (j : Fin 5) :
    (1 / 24 : Complex) * (1 / 24) * (1 / 24) * (targetInt j : Complex) = target j := by
  fin_cases j <;> norm_num [target, targetInt, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem dot_rows (a : Exp) :
    (∑ j : Fin 5, weights j * (if a.1 = 1 ∧ a.2.1 = 2 then rows a.2.2 else 0) j) = 0 := by
  by_cases h : a.1 = 1 ∧ a.2.1 = 2
  · simp only [if_pos h]
    generalize a.2.2 = c
    fin_cases c <;> norm_num [weights, rows, Fin.sum_univ_five,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
  · simp [h]

private theorem dot_target : (∑ j : Fin 5, weights j * target j) = 1 / 3 := by
  norm_num [weights, target, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_succ]

private theorem transfer_entry (X : Columns) (i j : Fin 24) :
    castMat (mat X) i j = (mat X i j : Complex) := rfl

private theorem monomial_coords (a : Exp) :
    castMat (mat (cMonomial a)) =
      castMat (mat (D 1)) ^ a.1.val * castMat (mat (D 2)) ^ a.2.1.val *
        castMat (mat (D 3)) ^ a.2.2.val := by
  simp only [cMonomial, transfer_mul, transfer_pow]

end

end SeminormalCertificate
