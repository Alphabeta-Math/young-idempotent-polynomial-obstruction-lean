import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

noncomputable def DegenerateAffineHeckeAlgebra : (
  ∀ d : Nat,
    let G := Sum (Fin d) (Fin (d - 1))
    let F := FreeAlgebra Complex G
    Sigma fun I : TwoSidedIdeal F =>
      Prod (AlgHom Complex F (RingCon.Quotient (TwoSidedIdeal.ringCon I)))
        (Prod (Module.Basis (FreeMonoid G) Complex F)
          (∀ (A : Type*) [Semiring A] [Algebra Complex A] (f : G → A),
            Unique { φ : AlgHom Complex F A //
              ∀ g : G, φ (FreeAlgebra.ι Complex g) = f g }))
) :=
  fun d =>
    let G := Sum (Fin d) (Fin (d - 1))
    let F := FreeAlgebra Complex G
    let x : Fin d → F := fun i => FreeAlgebra.ι Complex (Sum.inl i : G)
    let s : Fin (d - 1) → F := fun i => FreeAlgebra.ι Complex (Sum.inr i : G)
    let lo : Fin (d - 1) → Fin d :=
      fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩
    let hi : Fin (d - 1) → Fin d :=
      fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    let relators : Set F :=
      {r |
        (∃ i j : Fin d, r = x i * x j - x j * x i) ∨
        (∃ i : Fin (d - 1), r = s i ^ 2 - 1) ∨
        (∃ i j : Fin (d - 1), j.val = i.val + 1 ∧
          r = s i * s j * s i - s j * s i * s j) ∨
        (∃ i j : Fin (d - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
          r = s i * s j - s j * s i) ∨
        (∃ (i : Fin (d - 1)) (j : Fin d), j ≠ lo i ∧ j ≠ hi i ∧
          r = s i * x j - x j * s i) ∨
        (∃ i : Fin (d - 1), r = s i * x (hi i) - x (lo i) * s i - 1) ∨
        (∃ i : Fin (d - 1), r = x (hi i) * s i - s i * x (lo i) - 1)}
    let I := TwoSidedIdeal.span relators
    ⟨I, RingCon.mkₐ Complex (TwoSidedIdeal.ringCon I),
      FreeAlgebra.basisFreeMonoid Complex G,
      fun _ _ _ f =>
        { default := ⟨FreeAlgebra.lift Complex f, FreeAlgebra.lift_ι_apply f⟩
          uniq := fun φ => Subtype.ext
            ((FreeAlgebra.lift_unique f φ.val).mp (funext φ.property)) }⟩

def DegenerateAffineHeckePBW : Prop :=
  ∀ (K : Type*) [Field K] (d : Nat),
    let G := Sum (Fin d) (Fin (d - 1))
    let A := FreeAlgebra K G
    let x : Fin d → A := fun i => FreeAlgebra.ι K (Sum.inl i : G)
    let s : Fin (d - 1) → A := fun i => FreeAlgebra.ι K (Sum.inr i : G)
    let lo : Fin (d - 1) → Fin d :=
      fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩
    let hi : Fin (d - 1) → Fin d :=
      fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
    let relators : Set A :=
      {r |
        (∃ i j : Fin d, r = x i * x j - x j * x i) ∨
        (∃ i : Fin (d - 1), r = s i ^ 2 - 1) ∨
        (∃ i j : Fin (d - 1), j.val = i.val + 1 ∧
          r = s i * s j * s i - s j * s i * s j) ∨
        (∃ i j : Fin (d - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
          r = s i * s j - s j * s i) ∨
        (∃ (i : Fin (d - 1)) (j : Fin d), j ≠ lo i ∧ j ≠ hi i ∧
          r = s i * x j - x j * s i) ∨
        (∃ i : Fin (d - 1), r = s i * x (hi i) - x (lo i) * s i - 1) ∨
        (∃ i : Fin (d - 1), r = x (hi i) * s i - s i * x (lo i) - 1)}
    let I := TwoSidedIdeal.span relators
    let H := RingCon.Quotient (TwoSidedIdeal.ringCon I)
    let q := RingCon.mkₐ K (TwoSidedIdeal.ringCon I)
    ∃ groupImage : MonoidHom (Equiv.Perm (Fin d)) H,
      (∀ i : Fin (d - 1), groupImage (Equiv.swap (lo i) (hi i)) = q (s i)) ∧
      ∃ b : Module.Basis ((Fin d → Nat) × Equiv.Perm (Fin d)) K H,
        ∀ (a : Fin d → Nat) (w : Equiv.Perm (Fin d)),
          b (a, w) = List.prod (List.ofFn (fun i => q (x i) ^ a i)) * groupImage w

def ParabolicSandwichDegreeGap : Prop :=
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
  let W := Equiv.Perm (Fin 4)
  ∃ g : MonoidHom W H,
    (∀ i : Fin 3, g (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) ∧
    ∃ b : Module.Basis ((Fin 4 → Nat) × W) Complex H,
      (∀ (a : Fin 4 → Nat) (w : W), b (a, w) = dotMonomial a * g w) ∧
      let degree := fun (u : H) =>
        Finset.sup (Finsupp.support (Module.Basis.repr b u))
          (fun aw => Finset.sum Finset.univ aw.1)
      let J : Finset W := Finset.filter (fun w : W => w 3 = 3) Finset.univ
      let t := g (Equiv.swap (0 : Fin 4) 3)
      let A : H := Finset.sum J fun w => ((Equiv.Perm.sign w : Int) : Complex) • g w
      let B : H := Finset.sum J fun w => g w
      let eT : H := (8 : Complex)⁻¹ • ((1 + t) * A)
      let eR : H := (8 : Complex)⁻¹ • (B * (1 - t))
      ∀ F : MvPolynomial (Fin 4) Complex,
        ∃ DF : MvPolynomial (Fin 4) Complex,
          A * eval F * B = eval DF * B ∧
          let sandwich := eT * eval F * eR
          sandwich = (64 : Complex)⁻¹ • ((1 + t) * eval DF * B * (1 - t)) ∧
          (sandwich ≠ 0 →
            degree sandwich = MvPolynomial.totalDegree DF ∧ 3 ≤ degree sandwich)

example (h : DegenerateAffineHeckePBW.{0}) :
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
  let W := Equiv.Perm (Fin 4)
  ∃ g : MonoidHom W H,
    (∀ i : Fin 3, g (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) ∧
    ∃ b : Module.Basis ((Fin 4 → Nat) × W) Complex H,
      (∀ (a : Fin 4 → Nat) (w : W), b (a, w) = dotMonomial a * g w) :=
  h Complex 4
