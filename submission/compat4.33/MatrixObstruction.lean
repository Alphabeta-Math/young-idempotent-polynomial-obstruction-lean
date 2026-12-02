import SparseCertificate
import helpers.CyclicCommutantSpanning
import Mathlib.Tactic.NormNum

namespace CompatMatrixObstruction
noncomputable section
open scoped BigOperators
open CompatFiniteModel CompatSparseCertificate

abbrev V := Fin 24 → Complex
abbrev basis : Module.Basis (Fin 24) Complex V := Pi.basisFun Complex (Fin 24)
abbrev E := Module.End Complex V

def transfer : Matrix (Fin 24) (Fin 24) ℤ →+* E :=
  (Matrix.toLinAlgEquiv basis).toRingHom.comp ((Int.castRingHom Complex).mapMatrix)

def realize (a : ColumnMatrix) : E := transfer (matrix a)

theorem realize_mul (a b : ColumnMatrix) :
    realize (CompatSparseCertificate.cmul a b) = realize a * realize b := by
  rw [realize, CompatSparseCertificate.matrix_mul, map_mul]
  rfl

theorem realize_add (a b : ColumnMatrix) :
    realize (CompatSparseCertificate.cadd a b) = realize a + realize b := by
  rw [realize, CompatSparseCertificate.matrix_add, map_add]
  rfl

theorem realize_sub (a b : ColumnMatrix) :
    realize (CompatSparseCertificate.csub a b) = realize a - realize b := by
  rw [realize, CompatSparseCertificate.matrix_sub, map_sub]
  rfl

theorem realize_one : realize CompatSparseCertificate.cone = 1 := by
  rw [realize, CompatSparseCertificate.matrix_one, map_one]

theorem realize_pow (a : ColumnMatrix) (n : ℕ) :
    realize (CompatSparseCertificate.cpow a n) = realize a ^ n := by
  rw [realize, CompatSparseCertificate.matrix_pow, map_pow]
  rfl

def Z (i : Fin 4) : E := transfer (dotMatrix i)
def S (i : Fin 3) : E := transfer (reflectionMatrix i)
def M (k : Fin 24) : E := artin (Z 1) (Z 2) (Z 3) k

def tOp : E := (8 : Complex)⁻¹ • realize tNumerator
def sOp : E := (12 : Complex)⁻¹ • realize sNumerator
def rOp : E := (8 : Complex)⁻¹ • realize rNumerator
def L (k : Fin 24) : E := tOp * M k * rOp
def targetOp : E := tOp * (-Z 0) * sOp * (-Z 0) * rOp

theorem realizeM (k : Fin 24) : realize (mC k) = M k := by
  simp only [mC, M, artin, realize_mul, realize_pow]
  rfl

theorem realizeL (k : Fin 24) : L k = (64 : Complex)⁻¹ • realize (lNumerator k) := by
  unfold L tOp rOp
  rw [← realizeM]
  simp only [lNumerator, realize_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show (8 : Complex)⁻¹ * 8⁻¹ = 64⁻¹ by norm_num]

theorem realizeW : targetOp = (768 : Complex)⁻¹ • realize wNumerator := by
  unfold targetOp tOp sOp rOp
  change ((8 : Complex)⁻¹ • realize tNumerator) * (-realize (dotColumn 0)) *
    ((12 : Complex)⁻¹ • realize sNumerator) * (-realize (dotColumn 0)) *
    ((8 : Complex)⁻¹ • realize rNumerator) = _
  simp only [wNumerator, realize_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [show (8 : Complex)⁻¹ * (12⁻¹ * 8⁻¹) = 768⁻¹ by norm_num]
  apply congrArg (fun f : E => (768 : Complex)⁻¹ • f)
  have cancelSigns (a b c d : E) : a * (-b) * c * (-b) * d = a * b * c * b * d := by
    rw [mul_neg a b, neg_mul (a * b) c, neg_mul_neg]
  exact cancelSigns _ _ _ _

def entry (j : Fin 5) : E →ₗ[Complex] Complex :=
  (basis.coord (outIndex j)).comp (LinearMap.applyₗ (R := Complex) (basis (inIndex j)))
def v : E →ₗ[Complex] (Fin 5 → Complex) := LinearMap.pi entry
def weights : Fin 5 → Complex := ![-169, -209, -2, 32, 39]
def ell : E →ₗ[Complex] Complex := ∑ j, weights j • entry j

theorem entry_realize (a : ColumnMatrix) (j : Fin 5) :
    entry j (realize a) = (selected a j : Complex) := by
  change basis.repr ((Matrix.toLinAlgEquiv basis ((Int.castRingHom Complex).mapMatrix (matrix a)))
    (basis (inIndex j))) (outIndex j) = _
  rw [← LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_toLinAlgEquiv]
  rfl
def table : Fin 4 → Fin 5 → Complex :=
  ![![1/4, -1/8, -1/16, 1/2, 0], ![-1/16, 0, -1/32, 1/8, -3/8],
    ![1/16, -1/8, 1/32, 1/8, -1/2], ![-3/16, 1/8, -1/32, -15/16, 5/8]]
def targetEntries : Fin 5 → Complex := ![1/8, -1/8, 0, 1/4, -1/4]

theorem normalize_table (c : Fin 4) (j : Fin 5) :
    (64 : Complex)⁻¹ * (tableNumerator c j : Complex) = table c j := by
  fin_cases c <;> fin_cases j <;> norm_num [tableNumerator, table]

theorem normalize_target (j : Fin 5) :
    (768 : Complex)⁻¹ * (targetNumerator j : Complex) = targetEntries j := by
  fin_cases j <;> norm_num [targetNumerator, targetEntries]

theorem v_L (k : Fin 24) :
    v (L k) = if (exponents k).1 = 1 ∧ (exponents k).2.1 = 2 then table (exponents k).2.2 else 0 := by
  funext j
  change entry j (L k) = _
  rw [realizeL, map_smul, entry_realize, lNumerator_check]
  split_ifs <;> simp [normalize_table]

theorem v_target : v targetOp = targetEntries := by
  funext j
  change entry j targetOp = _
  rw [realizeW, map_smul, entry_realize, wNumerator_check]
  exact normalize_target j

theorem ell_read (U : E) : ell U = ∑ j, weights j * v U j := by
  simp only [ell, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem ell_table (c : Fin 4) : ∑ j, weights j * table c j = 0 := by
  fin_cases c <;> norm_num [Fin.sum_univ_succ, table, weights]

theorem ell_L (k : Fin 24) : ell (L k) = 0 := by
  rw [ell_read, v_L]
  split_ifs with h
  · exact ell_table _
  · simp

theorem ell_target : ell targetOp = 13/4 := by
  rw [ell_read, v_target]
  norm_num [Fin.sum_univ_succ, weights, targetEntries]


theorem M_as_transfer (k : Fin 24) :
    M k = transfer (matrix (CompatFiniteModel.monomialColumns k)) := by
  simp only [M, artin, CompatFiniteModel.monomialColumns,
    CompatFiniteModel.matrix_mul, CompatFiniteModel.matrix_pow, map_mul, map_pow]
  rfl

theorem cyclicM (k : Fin 24) : M k (basis 0) = basis k := by
  rw [M_as_transfer]
  apply basis.repr.injective
  ext i
  change basis.repr ((Matrix.toLinAlgEquiv basis
    ((Int.castRingHom Complex).mapMatrix (matrix (CompatFiniteModel.monomialColumns k))))
      (basis 0)) i = (basis.repr (basis k)) i
  rw [← LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrixAlgEquiv_toLinAlgEquiv]
  change ((matrix (CompatFiniteModel.monomialColumns k) i 0 : ℤ) : Complex) = _
  rw [CompatFiniteModel.cyclic_check]
  simp [Pi.single_apply, eq_comm]

theorem hZ (i j : Fin 4) : Commute (Z i) (Z j) :=
  (show Commute (dotMatrix i) (dotMatrix j) from CompatFiniteModel.dot_commute_check i j).map transfer

theorem indexedSpan (P : E) (hP : P ∈ Algebra.adjoin Complex (Set.range Z)) :
    ∃ c : (Fin 2 × Fin 3 × Fin 4) → Complex,
      P = ∑ a, c a • M (exponents.symm a) := by
  have hM (a : Fin 2 × Fin 3 × Fin 4) :
      Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val = M (exponents.symm a) := by
    simp only [M, artin, Equiv.apply_symm_apply]
  have hcyclic (a : Fin 2 × Fin 3 × Fin 4) :
      (Z 1 ^ a.1.val * Z 2 ^ a.2.1.val * Z 3 ^ a.2.2.val)
          ((basis.reindex exponents) (0, 0, 0)) = (basis.reindex exponents) a := by
    rw [hM, Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    rw [show exponents.symm (0, 0, 0) = 0 by decide]
    exact cyclicM _
  obtain ⟨c, hc⟩ := CyclicCommutantSpanning (basis.reindex exponents) Z hZ hcyclic P hP
  exact ⟨c, by simpa only [hM] using hc⟩

theorem ell_polynomial (P : E) (hP : P ∈ Algebra.adjoin Complex (Set.range Z)) :
    ell (tOp * P * rOp) = 0 := by
  obtain ⟨c, hc⟩ := indexedSpan P hP
  let f : E →ₗ[Complex] Complex :=
    ell.comp ((LinearMap.mulRight Complex rOp).comp (LinearMap.mulLeft Complex tOp))
  change f P = _
  rw [hc, map_sum]
  exact Finset.sum_eq_zero fun a _ => by
    rw [map_smul]
    change c a • ell (L (exponents.symm a)) = _
    rw [ell_L, smul_zero]

theorem separates (P : E) (hP : P ∈ Algebra.adjoin Complex (Set.range Z)) :
    targetOp ≠ tOp * P * rOp := by
  intro h
  have h' := congrArg ell h
  rw [ell_target, ell_polynomial P hP] at h'
  norm_num at h'

end
end CompatMatrixObstruction
