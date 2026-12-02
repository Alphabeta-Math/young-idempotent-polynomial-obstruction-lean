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
