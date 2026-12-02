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
  apply Equiv.ext
  intro x
  unfold embed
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
  decide +kernel

private theorem embed_swap3 (i j : Fin 3) :
    embed 3 (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  exact embed_swap _ _

private theorem term_mul {n : Nat} (a b : Perm n) : term a * term b = term (a * b) := by
  simp only [term, MonoidAlgebra.single_mul_single, one_mul]

private theorem term_one {n : Nat} : term (1 : Perm n) = 1 := by
  exact MonoidAlgebra.one_def.symm

private theorem signed_sum : A = (1 - trans 0 1) * (1 - J3) := by
  unfold A
  rw [perms3, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel)]
  have e01 : (0 : Fin 3) ≠ 1 := by decide
  have e02 : (0 : Fin 3) ≠ 2 := by decide
  have e12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [Finset.sum_singleton, map_one, map_mul, embed_swap3,
    Equiv.Perm.sign_swap e01, Equiv.Perm.sign_swap e02, Equiv.Perm.sign_swap e12,
    Units.val_mul, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
    neg_neg, neg_one_smul, one_smul, term_one, ← term_mul]
  unfold J3 trans
  noncomm_ring <;> abel

private theorem trivial_sum : B = (1 + trans 0 1) * (1 + J3) := by
  unfold B
  rw [perms3, Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel), Finset.sum_insert (by decide +kernel),
    Finset.sum_insert (by decide +kernel)]
  simp (config := { decide := true }) only [Finset.sum_singleton,
    map_one, map_mul, embed_swap3, term_one, ← term_mul]
  unfold J3 trans
  noncomm_ring <;> abel

private theorem extendedJ1 : extend 3 (extend 2 (jucys 1)) = trans 0 1 := by
  rw [jucys1, extend_trans, extend_trans] <;> rfl

private theorem extendedJ2 : extend 3 (jucys 2) = J3 := by
  rw [jucys2, map_add, extend_trans, extend_trans] <;> rfl

-- (16): specialize the checked recursion, which follows Alphabeta Math
-- steps 1.1 and 1.3. The finite lists witness each competing content;
-- the six-term parabolic expansions above give its normalized prefixes.
private theorem specializeT :
    projectorAt 3 tCells = ((1 / 6 : Complex) • A) * ((1 / 4 : Complex) • (J4 + 3)) := by
  obtain ⟨h1,h2,h3,c1,c2,c3⟩ := listsT
  simp only [projectorAt, h1,h2,h3,c1,c2,c3, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, map_one, one_mul, map_mul, map_smul,
    map_add, map_sub, map_intCast, 
    signed_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  try simp only [Nat.reduceAdd]
  rw [extendedJ1, extendedJ2, jucys3]
  norm_num
  try simp only [neg_div, neg_smul, neg_one_zsmul, ← smul_neg]
  try apply congrArg (fun x : K 4 => (1 / 24 : Complex) • x)
  noncomm_ring

private theorem specializeR :
    projectorAt 3 rCells = ((1 / 6 : Complex) • B) * ((1 / 4 : Complex) • (3 - J4)) := by
  obtain ⟨h1,h2,h3,c1,c2,c3⟩ := listsR
  simp only [projectorAt, h1,h2,h3,c1,c2,c3, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, map_one, one_mul, map_mul, map_smul,
    map_add, map_sub, map_intCast, 
    trivial_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  try simp only [Nat.reduceAdd]
  rw [extendedJ1, extendedJ2, jucys3]
  norm_num
  try simp only [neg_div, neg_smul, neg_one_zsmul, ← smul_neg]
  try apply congrArg (fun x : K 4 => (1 / 24 : Complex) • x)
  noncomm_ring

private theorem specializeS :
    projectorAt 3 sCells = (1 / 24 : Complex) • ((1 + trans 0 1) * (2 - J3) * (4 - J4 ^ 2)) := by
  obtain ⟨h1,h2,h3,c1,c2,c3⟩ := listsS
  simp only [projectorAt, h1,h2,h3,c1,c2,c3, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, map_one, one_mul, map_mul, map_smul,
    map_add, map_sub, map_intCast, 
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
  try simp only [Nat.reduceAdd]
  rw [extendedJ1, extendedJ2, jucys3]
  norm_num
  try simp only [neg_div, neg_smul, neg_one_zsmul, ← smul_neg]
  try apply congrArg (fun x : K 4 => (1 / 24 : Complex) • x)
  noncomm_ring

end

end SeminormalCertificate
namespace SeminormalCertificate

open scoped BigOperators

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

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
    rw [zsmul_eq_mul, Int.cast_id, ih]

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
  (cadd cone (cscale (-1) cJ3))) (cadd cJ4 (cscale 3 cone))
private def cR := cmul (cmul (cadd cone (C 0)) (cadd cone cJ3))
  (cadd (cscale 3 cone) (cscale (-1) cJ4))
private def cSFirst := cadd cone (C 0)
private def cSSecond := cadd (cscale 2 cone) (cscale (-1) cJ3)
private def cSThird := cadd (cscale 4 cone) (cscale (-1) (cpow cJ4 2))
private def cS := cmul (cmul cSFirst cSSecond) cSThird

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

private def rightColumn (j : Fin 5) : Column :=
  ![[(0,36),(1,24)], [(0,-24),(2,24)], [(0,6),(3,24)],
    [(0,36),(1,24)], [(0,-24),(2,24)]] j

private theorem right_column_check (j : Fin 5) (i : Fin 24) :
    mat cR i (colIndex j) = mat (fun _ => rightColumn j) i (colIndex j) := by
  simp only [CoinvariantModel.matrix, coefficients_eq]
  revert i
  fin_cases j <;> decide +kernel

private theorem left_mul_column (A B B' : Mat) (j : Fin 24)
    (h : ∀ i, B i j = B' i j) (i : Fin 24) : (A * B) i j = (A * B') i j := by
  simp only [Matrix.mul_apply, h]

private theorem left_cmul_column (A B B' : Columns) (j : Fin 24)
    (h : ∀ i, mat B i j = mat B' i j) (i : Fin 24) :
    mat (cmul A B) i j = mat (cmul A B') i j := by
  simp only [mat_mul]
  exact left_mul_column _ _ _ j h i

private def leftSelected : Columns := fun k =>
  [(0, if k = 20 then 4 else if k = 23 then -1 else 0),
   (1, if k = 20 then 8 else if k = 21 then 4 else if k = 23 then -6 else 0)]

private theorem left_check (j : Fin 5) (k : Fin 24) :
    mat cT (rowIndex j) k = mat leftSelected (rowIndex j) k := by
  simp only [CoinvariantModel.matrix, coefficients_eq]
  revert k
  fin_cases j <;> decide +kernel

private theorem cmul_row_congr (A A' B : Columns) (i : Fin 24)
    (h : ∀ k, mat A i k = mat A' i k) (j : Fin 24) :
    mat (cmul A B) i j = mat (cmul A' B) i j := by
  simp only [mat_mul, Matrix.mul_apply, h]

-- (17) and (18): perform only the selected column computations from the
-- reproduction instructions. Check intermediate columns before composing
-- the next operator to keep the kernel calculation small.
private theorem row_check (a : Exp) (j : Fin 5) :
    mat (cSandwich a) (rowIndex j) (colIndex j) = rowsInt a j := by
  have reassoc : mat (cSandwich a) = mat (cmul cT (cmul (cMonomial a) cR)) := by
    simp only [cSandwich, mat_mul, mul_assoc]
  rw [reassoc, cmul_row_congr _ leftSelected _ _ (left_check j)]
  rw [show mat (cmul leftSelected (cmul (cMonomial a) cR)) (rowIndex j) (colIndex j) =
    mat (cmul leftSelected (cmul (cMonomial a) (fun _ => rightColumn j))) (rowIndex j) (colIndex j) from
    left_cmul_column _ _ _ _ (left_cmul_column _ _ _ _ (right_column_check j)) _]
  simp only [CoinvariantModel.matrix, coefficients_eq]
  obtain ⟨a,b,c⟩ := a
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> decide +kernel

private def leftStage1 : Columns := fun k =>
  [(0, if k = 8 then -4 else if k = 11 then 1 else 0),
   (1, if k = 8 then -8 else if k = 9 then -4 else if k = 11 then 6 else 0)]

private theorem left_stage_1 (j : Fin 5) (k : Fin 24) :
    mat (cmul leftSelected (D 0)) (rowIndex j) k = mat leftStage1 (rowIndex j) k := by
  simp only [CoinvariantModel.matrix, coefficients_eq]
  revert k
  fin_cases j <;> decide +kernel

private def leftStage2 : Columns := fun k =>
  [(0, if k = 8 then -8 else if k = 11 then 2 else if k = 16 then 4 else if k = 19 then -1 else if k = 20 then 4 else if k = 23 then -1 else 0),
   (1, if k = 8 then -16 else if k = 9 then -8 else if k = 11 then 12 else if k = 16 then 8 else if k = 17 then 4 else if k = 19 then -6 else if k = 20 then 8 else if k = 21 then 4 else if k = 23 then -6 else 0)]

private theorem left_stage_2 (j : Fin 5) (k : Fin 24) :
    mat (cmul leftStage1 (cSFirst)) (rowIndex j) k = mat leftStage2 (rowIndex j) k := by
  simp only [CoinvariantModel.matrix, coefficients_eq]
  revert k
  fin_cases j <;> decide +kernel

private def leftStage3 : Columns := fun k =>
  [(0, if k = 8 then -24 else if k = 11 then 6 else if k = 16 then 12 else if k = 19 then -3 else if k = 20 then 12 else if k = 23 then -3 else 0),
   (1, if k = 8 then -48 else if k = 9 then -24 else if k = 11 then 36 else if k = 16 then 24 else if k = 17 then 12 else if k = 19 then -18 else if k = 20 then 24 else if k = 21 then 12 else if k = 23 then -18 else 0)]

private theorem left_stage_3 (j : Fin 5) (k : Fin 24) :
    mat (cmul leftStage2 (cSSecond)) (rowIndex j) k = mat leftStage3 (rowIndex j) k := by
  simp only [CoinvariantModel.matrix, coefficients_eq]
  revert k
  fin_cases j <;> decide +kernel

private def leftStage4 : Columns := fun k =>
  [(0, if k = 5 then 24 else if k = 6 then -96 else if k = 7 then 72 else if k = 8 then -48 else if k = 9 then 72 else if k = 10 then 24 else if k = 11 then -60 else if k = 13 then -12 else if k = 14 then 48 else if k = 15 then -36 else if k = 16 then 12 else if k = 19 then -6 else if k = 20 then -24 else if k = 22 then -12 else if k = 23 then 30 else 0),
   (1, if k = 5 then 48 else if k = 6 then -240 else if k = 7 then 240 else if k = 8 then -96 else if k = 9 then 144 else if k = 10 then 96 else if k = 11 then -240 else if k = 13 then -24 else if k = 14 then 120 else if k = 15 then -120 else if k = 16 then 24 else if k = 17 then 24 else if k = 18 then -48 else if k = 20 then -72 else if k = 21 then 48 else if k = 22 then -48 else if k = 23 then 120 else 0)]

private theorem left_stage_4 (j : Fin 5) (k : Fin 24) :
    mat (cmul leftStage3 (cJ4)) (rowIndex j) k = mat leftStage4 (rowIndex j) k := by
  simp only [CoinvariantModel.matrix, coefficients_eq]
  revert k
  fin_cases j <;> decide +kernel

private def leftStage5 : Columns := fun k =>
  [(0, if k = 5 then 48 else if k = 6 then -48 else if k = 8 then -96 else if k = 10 then 48 else if k = 13 then -24 else if k = 14 then 24 else if k = 16 then 24 else if k = 20 then 24 else if k = 22 then -24 else 0),
   (1, if k = 5 then 96 else if k = 6 then -96 else if k = 7 then -48 else if k = 8 then -192 else if k = 9 then -96 else if k = 10 then 192 else if k = 11 then 48 else if k = 13 then -48 else if k = 14 then 48 else if k = 15 then 24 else if k = 16 then 48 else if k = 17 then 48 else if k = 18 then -24 else if k = 20 then 48 else if k = 21 then 24 else if k = 22 then -96 else if k = 23 then -24 else 0)]

private theorem left_stage_5 (j : Fin 5) (k : Fin 24) :
    mat (cmul leftStage4 (cJ4)) (rowIndex j) k = mat leftStage5 (rowIndex j) k := by
  simp only [CoinvariantModel.matrix, coefficients_eq]
  revert k
  fin_cases j <;> decide +kernel

private def targetInt : Fin 5 → ℤ := ![576, -576, 0, 1152, -1152]

private theorem target_check (j : Fin 5) :
    mat cTarget (rowIndex j) (colIndex j) = targetInt j := by
  -- Keep the J₄² composition in two steps before extracting the final entries.
  have he : mat cTarget =
      mat (cmul (cadd (cscale 4 (cmul (cmul (cmul cT (D 0)) cSFirst) cSSecond))
        (cscale (-1) (cmul (cmul (cmul (cmul (cmul cT (D 0)) cSFirst) cSSecond) cJ4) cJ4)))
      (cmul (D 0) cR)) := by
    simp only [cTarget, cS, cSThird, mat_mul, mat_add, mat_scale, mat_pow,
      mat_one, pow_two, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_assoc]
  rw [he]
  have h3 : ∀ k, mat (cmul (cmul (cmul cT (D 0)) cSFirst) cSSecond) (rowIndex j) k =
      mat leftStage3 (rowIndex j) k := by
    intro k
    rw [cmul_row_congr _ leftStage2 _ _ (fun l => by
      rw [cmul_row_congr _ leftStage1 _ _ (fun m => by
        rw [cmul_row_congr _ leftSelected _ _ (left_check j), left_stage_1])]
      exact left_stage_2 j l)]
    exact left_stage_3 j k
  have h5 : ∀ k, mat (cmul (cmul (cmul (cmul (cmul cT (D 0)) cSFirst) cSSecond) cJ4) cJ4)
      (rowIndex j) k = mat leftStage5 (rowIndex j) k := by
    intro k
    rw [cmul_row_congr _ leftStage4 _ _ (fun l => by
      rw [cmul_row_congr _ leftStage3 _ _ h3]
      exact left_stage_4 j l)]
    exact left_stage_5 j k
  have hL : ∀ k, mat (cadd (cscale 4 (cmul (cmul (cmul cT (D 0)) cSFirst) cSSecond))
      (cscale (-1) (cmul (cmul (cmul (cmul (cmul cT (D 0)) cSFirst) cSSecond) cJ4) cJ4)))
      (rowIndex j) k =
      mat (cadd (cscale 4 leftStage3) (cscale (-1) leftStage5)) (rowIndex j) k := by
    intro k
    simp only [mat_add, mat_scale, Matrix.add_apply, Matrix.smul_apply, h3 k, h5 k]
  rw [cmul_row_congr _ _ _ _ hL]
  rw [show mat (cmul (cadd (cscale 4 leftStage3) (cscale (-1) leftStage5)) (cmul (D 0) cR))
    (rowIndex j) (colIndex j) =
    mat (cmul (cadd (cscale 4 leftStage3) (cscale (-1) leftStage5))
      (cmul (D 0) (fun _ => rightColumn j))) (rowIndex j) (colIndex j) from
    left_cmul_column _ _ _ _ (left_cmul_column _ _ _ _ (right_column_check j)) _]
  simp only [CoinvariantModel.matrix, coefficients_eq]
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
  have h24' : φ (term (Equiv.swap 1 3)) = castMat (mat c24) := h24
  have h14 : φ (trans 0 3) = castMat (mat c14) := by
    unfold trans c14
    simp only [swap14_word, lifted_word, h, h24', mat_mul,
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
    simp only [cS, cSFirst, cSSecond, cSThird, map_mul, map_smul, map_sub, map_add, map_one, map_ofNat, map_pow, h1,h3,h4,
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

set_option maxHeartbeats 2000000 in
theorem SeminormalSeparatingCertificate : (
let P := MvPolynomial (Fin 4) Complex
let z : Fin 4 → P := MvPolynomial.X
let I : Ideal P :=
  Ideal.span (Set.range (fun j : Fin 4 => MvPolynomial.esymm (Fin 4) Complex (j.val + 1)))
let V := HasQuotient.Quotient P I
let q : AlgHom Complex P V := Ideal.Quotient.mkₐ Complex I
let Z : Fin 4 → Module.End Complex V := fun j => LinearMap.mulLeft Complex (q (z j))
let exponents : Fin 24 ≃ (Fin 2 × Fin 3 × Fin 4) :=
  Equiv.trans (Equiv.symm (finProdFinEquiv : (Fin 2 × Fin 12) ≃ Fin 24))
    (Equiv.prodCongr (Equiv.refl (Fin 2))
      (Equiv.symm (finProdFinEquiv : (Fin 3 × Fin 4) ≃ Fin 12)))
let D := DegenerateAffineHeckeAlgebra.{0} 4
let H := RingCon.Quotient (TwoSidedIdeal.ringCon D.1)
let x : Fin 4 → H :=
  fun j => D.2.1 (FreeAlgebra.ι Complex (Sum.inl j : Sum (Fin 4) (Fin 3)))
let s : Fin 3 → H :=
  fun i => D.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
let σ : Fin 3 → AlgHom Complex P P :=
  fun i => MvPolynomial.rename (Equiv.swap (Fin.castSucc i) (Fin.succ i))
let G := Equiv.Perm (Fin 4)
let K := MonoidAlgebra Complex G
let Shape := {d : YoungDiagram // YoungDiagram.card d = 4}
let Std := fun d : Shape =>
  {t : StandardYoungTableau.1 4 d // StandardYoungTableau.2.1 4 d t}
let tShape : Shape := ⟨YoungDiagram.ofRowLens [2, 1, 1] (by decide), rfl⟩
let sShape : Shape := ⟨YoungDiagram.ofRowLens [2, 2] (by decide), rfl⟩
let rShape : Shape := ⟨YoungDiagram.ofRowLens [3, 1] (by decide), rfl⟩
∀ (T : Std tShape) (S : Std sShape) (R : Std rShape),
  (∀ i : Fin 4, (Equiv.symm (Subtype.val T) i).val = ![(0, 0), (1, 0), (2, 0), (0, 1)] i) →
  (∀ i : Fin 4, (Equiv.symm (Subtype.val S) i).val = ![(0, 0), (0, 1), (1, 0), (1, 1)] i) →
  (∀ i : Fin 4, (Equiv.symm (Subtype.val R) i).val = ![(0, 0), (0, 1), (0, 2), (1, 0)] i) →
  ∀ g : MonoidHom G H,
    (∀ i : Fin 3, g (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) →
    ∀ (basis : Module.Basis (Fin 24) Complex V)
        (dd : Fin 3 → Module.End Complex P) (ρ : AlgHom Complex H (Module.End Complex V)),
      (∀ k : Fin 24,
        let (a, b, c) := exponents k
        basis k = q (z 1 ^ a.val * z 2 ^ b.val * z 3 ^ c.val)) →
      (∀ (i : Fin 3) (f : P),
        (z (Fin.castSucc i) - z (Fin.succ i)) * dd i f = f - σ i f) →
      (∀ j : Fin 4, ρ (x j) = -Z j) →
      (∀ (i : Fin 3) (f : P), ρ (s i) (q f) = q (σ i f + dd i f)) →
      let ι : AlgHom Complex K H := MonoidAlgebra.lift Complex H G g
      let groupTerm : G → K := fun w => MonoidAlgebra.single w 1
      let swapTerm : Fin 4 → Fin 4 → K := fun i j => groupTerm (Equiv.swap i j)
      let embed := Equiv.Perm.viaEmbeddingHom (Fin.castSuccEmb (n := 3))
      let A : K := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin 3))) (fun w =>
        (Int.cast (Equiv.Perm.sign w).val : Complex) • groupTerm (embed w))
      let B : K := Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin 3))) (fun w =>
        groupTerm (embed w))
      let J₃ := swapTerm 0 2 + swapTerm 1 2
      let J₄ := swapTerm 0 3 + swapTerm 1 3 + swapTerm 2 3
      let eT := SeminormalTableauProjector 4 (by decide) tShape T
      let eS := SeminormalTableauProjector 4 (by decide) sShape S
      let eR := SeminormalTableauProjector 4 (by decide) rShape R
      let v : Module.End Complex V → Fin 5 → Complex := fun L =>
        ![basis.repr (L (q (z 3))) 0,
          basis.repr (L (q (z 3 ^ 2))) 0,
          basis.repr (L (q (z 3 ^ 3))) 0,
          basis.repr (L (q (z 3))) 1,
          basis.repr (L (q (z 3 ^ 2))) 1]
      let weights : Fin 5 → Complex := ![-48, -62, 16, 8, 11]
      let ell : Module.End Complex V → Complex := fun L =>
        Finset.sum Finset.univ (fun j : Fin 5 => weights j * v L j)
      let L : Module.End Complex V → Module.End Complex V :=
        fun M => ρ (ι eT) * M * ρ (ι eR)
      let M : Fin 2 × Fin 3 × Fin 4 → Module.End Complex V :=
        fun a => Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val
      let W := ρ (ι eT * x 0 * ι eS * x 0 * ι eR)
      let rows : Fin 4 → Fin 5 → Complex :=
        ![![1 / 4, -1 / 6, 0, 2 / 3, -1 / 3],
          ![0, -1 / 24, 0, 1 / 4, -5 / 12],
          ![-1 / 24, 0, 0, -1 / 4, 0],
          ![-1 / 16, 1 / 24, -1 / 96, -3 / 8, 1 / 4]]
      eT = ((1 / 6 : Complex) • A) * ((1 / 4 : Complex) • (J₄ + 3)) ∧
      eR = ((1 / 6 : Complex) • B) * ((1 / 4 : Complex) • (3 - J₄)) ∧
      eS = (1 / 24 : Complex) • ((1 + swapTerm 0 1) * (2 - J₃) * (4 - J₄ ^ 2)) ∧
      (∀ a : Fin 2 × Fin 3 × Fin 4,
        v (L (M a)) = (if a.1 = 1 ∧ a.2.1 = 2 then rows a.2.2 else 0) ∧
        ell (L (M a)) = 0) ∧
      v W = ![1 / 24, -1 / 24, 0, 1 / 12, -1 / 12] ∧
      ell W = 1 / 3 ∧ ell W ≠ 0 ∧
      (∀ F ∈ Algebra.adjoin Complex (Set.range Z), ell (L F) = 0)
) :=
by
  intro P z I V q Z exponents D H x s σ G K Shape Std tShape sShape rShape
  intro T S R hT hS hR g hg b dd ρ hb hd hx hs
  intro ι groupTerm swapTerm embed A B J₃ J₄ eT eS eR v weights ell L M W rows
  classical
  have hTdef : eT = SeminormalCertificate.projectorAt 3 SeminormalCertificate.tCells := by
    change SeminormalTableauProjector 4 (by decide) tShape T = _
    rw [SeminormalCertificate.projector_unfold, funext hT] <;> rfl
  have hRdef : eR = SeminormalCertificate.projectorAt 3 SeminormalCertificate.rCells := by
    change SeminormalTableauProjector 4 (by decide) rShape R = _
    rw [SeminormalCertificate.projector_unfold, funext hR] <;> rfl
  have hSdef : eS = SeminormalCertificate.projectorAt 3 SeminormalCertificate.sCells := by
    change SeminormalTableauProjector 4 (by decide) sShape S = _
    rw [SeminormalCertificate.projector_unfold, funext hS] <;> rfl
  refine ⟨hTdef.trans SeminormalCertificate.specializeT,
    hRdef.trans SeminormalCertificate.specializeR, hSdef.trans SeminormalCertificate.specializeS, ?_⟩
  -- MO469530, “Some further observations,” does not justify quotienting
  -- the original algebra by the positive-degree symmetric ideal: its
  -- rank-three corner e_column x₁ e_hook has leading identity coefficient
  -- (x₁ - 2*x₂ + x₃)/18, which remains nonzero after multiplying by
  -- x₁ + x₂ + x₃ by PBW. Here the registered coinvariant model supplies
  -- an actual complex representation, so this specialization is legitimate.
  have hbasis : b = CoinvariantModel.basis := by
    apply DFunLike.ext
    intro k
    exact (hb k).trans (CoinvariantModel.basis_apply k).symm
  let coords := (LinearMap.toMatrixAlgEquiv b).toAlgHom
  let φ := coords.comp (ρ.comp ι)
  have hZ (i : Fin 4) : coords (Z i) =
      CoinvariantModel.complexMatrix (CoinvariantModel.dotMatrix i) := by
    change LinearMap.toMatrixAlgEquiv b (Z i) = _
    rw [hbasis]
    exact SeminormalCertificate.dot_coords i
  have hτ (i : Fin 3) : ρ (s i) = CoinvariantModel.quotientTau i := by
    apply LinearMap.ext
    intro v
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective Complex I v
    change ρ (s i) (q f) = _
    rw [hs, CoinvariantModel.quotientTau_q]
    change q (σ i f + dd i f) = q (σ i f + CoinvariantModel.divided i f)
    rw [SeminormalCertificate.dd_unique dd hd]
  have href (i : Fin 3) : φ (SeminormalCertificate.term (CoinvariantModel.swap i)) =
      CoinvariantModel.complexMatrix (CoinvariantModel.reflectionMatrix i) := by
    change coords (ρ (ι (MonoidAlgebra.single (CoinvariantModel.swap i) 1))) = _
    have hi : ι (MonoidAlgebra.single (CoinvariantModel.swap i) 1) = s i := by
      change (MonoidAlgebra.lift Complex H G g) (MonoidAlgebra.single (CoinvariantModel.swap i) 1) = _
      rw [MonoidAlgebra.lift_single, one_smul, hg]
    rw [hi, hτ]
    change LinearMap.toMatrixAlgEquiv b (CoinvariantModel.quotientTau i) = _
    rw [hbasis]
    exact SeminormalCertificate.reflection_coords i
  obtain ⟨hφT, hφR, hφS⟩ := SeminormalCertificate.image_projects φ href
  have hρT : coords (ρ (ι eT)) = (1 / 24 : Complex) •
      SeminormalCertificate.castMat (SeminormalCertificate.mat SeminormalCertificate.cT) := by
    change φ eT = _
    rw [hTdef]
    exact hφT
  have hρR : coords (ρ (ι eR)) = (1 / 24 : Complex) •
      SeminormalCertificate.castMat (SeminormalCertificate.mat SeminormalCertificate.cR) := by
    change φ eR = _
    rw [hRdef]
    exact hφR
  have hρS : coords (ρ (ι eS)) = (1 / 24 : Complex) •
      SeminormalCertificate.castMat (SeminormalCertificate.mat SeminormalCertificate.cS) := by
    change φ eS = _
    rw [hSdef]
    exact hφS
  have hpick (F : Module.End Complex V) (j : Fin 5) :
      v F j = coords F (SeminormalCertificate.rowIndex j) (SeminormalCertificate.colIndex j) := by
    have b1 : b 1 = q (z 3) := by
      rw [hb]
      change q (z 1 ^ 0 * z 2 ^ 0 * z 3 ^ 1) = q (z 3)
      simp
    have b2 : b 2 = q (z 3 ^ 2) := by
      rw [hb]
      change q (z 1 ^ 0 * z 2 ^ 0 * z 3 ^ 2) = q (z 3 ^ 2)
      simp
    have b3 : b 3 = q (z 3 ^ 3) := by
      rw [hb]
      change q (z 1 ^ 0 * z 2 ^ 0 * z 3 ^ 3) = q (z 3 ^ 3)
      simp
    change v F j = LinearMap.toMatrixAlgEquiv b F _ _
    rw [LinearMap.toMatrixAlgEquiv_apply]
    fin_cases j <;> first
      | exact (congrArg (fun h => b.repr (F h) 0) b1).symm
      | exact (congrArg (fun h => b.repr (F h) 0) b2).symm
      | exact (congrArg (fun h => b.repr (F h) 0) b3).symm
      | exact (congrArg (fun h => b.repr (F h) 1) b1).symm
      | exact (congrArg (fun h => b.repr (F h) 1) b2).symm
  have hrow (a : SeminormalCertificate.Exp) : v (L (M a)) =
      (if a.1 = 1 ∧ a.2.1 = 2 then rows a.2.2 else 0) := by
    funext j
    rw [hpick]
    have hnum : coords (L (M a)) =
        ((1 / 24 : Complex) * (1 / 24)) • SeminormalCertificate.castMat
          (SeminormalCertificate.mat (SeminormalCertificate.cSandwich a)) := by
      change coords (ρ (ι eT) * (Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val) *
        ρ (ι eR)) = _
      simp only [map_mul, map_pow, hρT, hρR, hZ, SeminormalCertificate.cSandwich,
        SeminormalCertificate.transfer_mul, SeminormalCertificate.monomial_coords,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    rw [hnum, Matrix.smul_apply, SeminormalCertificate.transfer_entry,
      SeminormalCertificate.row_check, smul_eq_mul]
    exact SeminormalCertificate.scaled_row a j
  have hrow_zero (a : SeminormalCertificate.Exp) : ell (L (M a)) = 0 := by
    change (∑ j : Fin 5, weights j * v (L (M a)) j) = 0
    rw [hrow]
    exact SeminormalCertificate.dot_rows a
  have htarget : v W = SeminormalCertificate.target := by
    funext j
    rw [hpick]
    have hnum : coords W =
        ((1 / 24 : Complex) * (1 / 24) * (1 / 24)) • SeminormalCertificate.castMat
          (SeminormalCertificate.mat SeminormalCertificate.cTarget) := by
      change coords (ρ (ι eT * x 0 * ι eS * x 0 * ι eR)) = _
      simp only [map_mul, hx, map_neg, hρT, hρS, hρR, hZ, SeminormalCertificate.cTarget,
        SeminormalCertificate.transfer_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, mul_neg, neg_mul, smul_neg, neg_neg, mul_assoc (1 / 24 : Complex) (1 / 24)]
    rw [hnum, Matrix.smul_apply, SeminormalCertificate.transfer_entry,
      SeminormalCertificate.target_check, smul_eq_mul]
    exact SeminormalCertificate.scaled_target j
  have hvalue : ell W = 1 / 3 := by
    change (∑ j : Fin 5, weights j * v W j) = 1 / 3
    rw [htarget]
    exact SeminormalCertificate.dot_target
  refine ⟨fun a => ⟨hrow a, hrow_zero a⟩, htarget, hvalue, by rw [hvalue]; norm_num, ?_⟩
  -- Lemma 3 uses the constant Artin vector and the actual multiplication
  -- operators. The resulting span is over ℂ and applies in every degree.
  let rb := b.reindex exponents
  let mulQ := (Algebra.lmul Complex V).comp q
  have mulQz (i) : mulQ (z i) = Z i := rfl
  have hcomm (i j) : Commute (Z i) (Z j) :=
    (Commute.all (z i) (z j)).map mulQ
  have hcycle (a : SeminormalCertificate.Exp) : M a (rb (0,0,0)) = rb a := by
    have rb_apply (c : SeminormalCertificate.Exp) :
        rb c = q (z 1 ^ c.1.val * z 2 ^ c.2.1.val * z 3 ^ c.2.2.val) := by
      let mon : SeminormalCertificate.Exp → V :=
        fun d => q (z 1 ^ d.1.val * z 2 ^ d.2.1.val * z 3 ^ d.2.2.val)
      calc
        rb c = b (exponents.symm c) := b.reindex_apply exponents c
        _ = mon (exponents (exponents.symm c)) := hb _
        _ = mon c := congrArg mon (exponents.apply_symm_apply c)
    have hm : M a = mulQ (z 1 ^ a.1.val * z 2 ^ a.2.1.val * z 3 ^ a.2.2.val) := by
      simp only [map_mul, map_pow, mulQz, M]
    rw [rb_apply, rb_apply, hm]
    change q (z 1 ^ a.1.val * z 2 ^ a.2.1.val * z 3 ^ a.2.2.val) *
      q (z 1 ^ 0 * z 2 ^ 0 * z 3 ^ 0) = _
    simp
  intro F hF
  obtain ⟨c, hc⟩ := CyclicCommutantSpanning rb Z hcomm hcycle F hF
  let detection : Module.End Complex V →ₗ[Complex] Complex := {
    toFun := fun F => ell (L F)
    map_add' := by
      intro F G
      change (∑ j : Fin 5, weights j * v (L (F + G)) j) =
        (∑ j : Fin 5, weights j * v (L F) j) + (∑ j : Fin 5, weights j * v (L G) j)
      simp only [hpick, L, mul_add, add_mul, map_add, Matrix.add_apply, Finset.sum_add_distrib]
    map_smul' := by
      intro r F
      change (∑ j : Fin 5, weights j * v (L (r • F)) j) =
        r * (∑ j : Fin 5, weights j * v (L F) j)
      simp only [hpick, L, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul,
        Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring }
  change detection F = 0
  rw [hc, map_sum]
  exact Finset.sum_eq_zero fun a _ => by
    rw [map_smul]
    change c a • ell (L (M a)) = 0
    rw [hrow_zero, smul_zero]

#print axioms SeminormalSeparatingCertificate
