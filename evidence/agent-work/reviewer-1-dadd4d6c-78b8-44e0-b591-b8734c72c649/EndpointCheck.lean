import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Finsupp.MonomialOrder.DegLex

noncomputable def DegenerateAffineHeckeAlgebra :
∀ d : Nat,
  let G := Sum (Fin d) (Fin (d - 1))
  let F := FreeAlgebra Complex G
  Sigma fun I : TwoSidedIdeal F =>
    Prod (AlgHom Complex F (RingCon.Quotient (TwoSidedIdeal.ringCon I)))
      (Prod (Module.Basis (FreeMonoid G) Complex F)
        (∀ (A : Type*) [Semiring A] [Algebra Complex A] (f : G → A),
          Unique { φ : AlgHom Complex F A //
            ∀ g : G, φ (FreeAlgebra.ι Complex g) = f g })) :=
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

noncomputable def EndpointCheck : Prop := by
  classical
  exact (
    ∀ (n : Nat), 0 < n →
      let G := Sum (Fin n) (Fin (n - 1))
      let presentation := _root_.DegenerateAffineHeckeAlgebra.{0} n
      let H := RingCon.Quotient (TwoSidedIdeal.ringCon presentation.1)
      let x : Fin n → H := fun i => presentation.2.1 (FreeAlgebra.ι Complex (Sum.inl i : G))
      let s : Fin (n - 1) → H := fun i => presentation.2.1 (FreeAlgebra.ι Complex (Sum.inr i : G))
      let lo : Fin (n - 1) → Fin n :=
        fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩
      let hi : Fin (n - 1) → Fin n := fun i => ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩
      let Pn := MvPolynomial (Fin n) Complex
      let symmetry := MvPolynomial.symmetricSubalgebra (Fin n) Complex
      let Z := ↥symmetry
      let Artin := (i : Fin n) → Fin (i.val + 1)
      let W := Equiv.Perm (Fin n)
      let I := Artin × W
      let artinMonomial : Artin → Pn := fun a =>
        Finset.prod Finset.univ (fun i : Fin n => MvPolynomial.X i ^ (a i).val)
      ∃ (dot : AlgHom Complex Pn H) (perm : MonoidHom W H),
        (∀ i : Fin n, dot (MvPolynomial.X i) = x i) ∧
        Function.Injective dot ∧
        (∀ i : Fin (n - 1), perm (Equiv.swap (lo i) (hi i)) = s i) ∧
        ∃ central : ∀ (c : Z) (y : H), dot c.val * y = y * dot c.val,
          letI : Algebra Z Pn := RingHom.toAlgebra (Subalgebra.val symmetry).toRingHom
          letI : Algebra Z H :=
            RingHom.toAlgebra' (AlgHom.comp dot (Subalgebra.val symmetry)).toRingHom central
          ∃ (artin : Module.Basis Artin Z Pn) (pbw : Module.Basis I Z H),
            Fintype.card Artin = Nat.factorial n ∧
            Fintype.card I = (Nat.factorial n)^2 ∧
            (∀ a : Artin, artin a = artinMonomial a) ∧
            (∀ (a : Artin) (w : W), pbw (a, w) = dot (artin a) * perm w) ∧
            ∃ parameter : AlgEquiv Complex Z Pn,
              let Partition := {d : YoungDiagram // YoungDiagram.card d = n}
              let Cell := Nat × Nat
              let Cells := fun d : Partition => YoungDiagram.cells d.val
              let Std := fun d : Partition =>
                {t : {c : Cell // c ∈ Cells d} ≃ Fin n //
                  (∀ (i j : Nat) (h : (i, j) ∈ Cells d) (hr : (i, j + 1) ∈ Cells d),
                    t ⟨(i, j), h⟩ < t ⟨(i, j + 1), hr⟩) ∧
                  (∀ (i j : Nat) (h : (i, j) ∈ Cells d) (hc : (i + 1, j) ∈ Cells d),
                    t ⟨(i, j), h⟩ < t ⟨(i + 1, j), hc⟩)}
              let prefixSum := fun (d : Partition) (k : Nat) =>
                Finset.sum (Finset.range k) (YoungDiagram.rowLen d.val)
              let strictDom := fun a b : Partition =>
                a ≠ b ∧ ∀ k : Nat, prefixSum a k ≤ prefixSum b k
              let cover := fun a b : Partition =>
                strictDom a b ∧ ¬ ∃ d : Partition, strictDom a d ∧ strictDom d b
              let content : Cell → Int := fun c => Int.ofNat c.2 - Int.ofNat c.1
              let addableContents := fun cells : Finset Cell =>
                let candidates :=
                  insert (0, 0) (Finset.image (fun c : Cell => (c.1, c.2 + 1)) cells ∪
                    Finset.image (fun c : Cell => (c.1 + 1, c.2)) cells)
                Finset.image content (Finset.filter (fun c : Cell =>
                  c ∉ cells ∧ (c.1 = 0 ∨ (c.1 - 1, c.2) ∈ cells) ∧
                    (c.2 = 0 ∨ (c.1, c.2 - 1) ∈ cells)) candidates)
              let projector := fun (rowColumn : Bool) (d : Partition) (U : Std d) =>
                let cellAt : Fin n → Cell := fun i => (Equiv.symm U.val i).val
                if rowColumn = true then
                  let rows := Finset.filter
                    (fun w : W => ∀ k : Fin n, (cellAt (w k)).1 = (cellAt k).1) Finset.univ
                  let cols := Finset.filter
                    (fun w : W => ∀ k : Fin n, (cellAt (w k)).2 = (cellAt k).2) Finset.univ
                  let hooks := Finset.prod (Cells d) (fun c =>
                    YoungDiagram.rowLen d.val c.1 + YoungDiagram.colLen d.val c.2 -
                      (c.1 + c.2 + 1))
                  ((Nat.cast hooks : Complex)⁻¹) •
                    (Finset.sum rows (fun w => perm w) *
                      Finset.sum cols (fun w =>
                        (Int.cast (↑(Equiv.Perm.sign w) : Int) : Complex) • perm w))
                else
                  List.prod (List.ofFn (fun k : Fin n =>
                    let earlier := Finset.filter (fun i : Fin n => i < k) Finset.univ
                    let previous := Finset.image cellAt earlier
                    let others := Finset.erase (addableContents previous) (content (cellAt k))
                    let J := Finset.sum earlier (fun i => perm (Equiv.swap i k))
                    List.prod (List.map (fun a : Int =>
                      ((Int.cast (content (cellAt k) - a) : Complex)⁻¹) •
                        (J - (Int.cast a : H))) (Finset.sort others (fun a b => a ≤ b)))))
              let Coordinate := I → Pn
              let centralCoord : H → I → Z := fun y i => Module.Basis.repr pbw y i
              let coord : H → Coordinate := fun y i => parameter (centralCoord y i)
              let coordOrder := Fintype.equivFin I
              let order : MonomialOrder (Fin n) := MonomialOrder.degLex
              let supported := fun (v : Coordinate) (i : I) (a : Fin n →₀ Nat) =>
                AddMonoidAlgebra.coeff (v i) a ≠ 0
              let leading := fun (v : Coordinate) (i : I) (a : Fin n →₀ Nat) =>
                supported v i a ∧ ∀ (j : I) (b : Fin n →₀ Nat), supported v j b →
                  coordOrder j < coordOrder i ∨ j = i ∧ order.toSyn b ≤ order.toSyn a
              (∀ i : Fin n, parameter.symm (MvPolynomial.X i) =
                  ⟨MvPolynomial.esymm (Fin n) Complex (i.val + 1),
                    MvPolynomial.esymm_isSymmetric (Fin n) Complex (i.val + 1)⟩) ∧
              ∀ (rowColumn : Bool) (lam mu nu : Partition), cover lam mu → cover mu nu →
                ∀ (T : Std lam) (S : Std mu) (R : Std nu),
                  let eT := projector rowColumn lam T
                  let eS := projector rowColumn mu S
                  let eR := projector rowColumn nu R
                  let sandwich := fun a : Artin => eT * dot (artin a) * eR
                  let centralColumn := fun a : Artin => centralCoord (sandwich a)
                  let centralSpan := Submodule.span Z (Set.range centralColumn)
                  let column := fun a : Artin => coord (sandwich a)
                  let M := Submodule.span Pn (Set.range column)
                  ∃ (m : Nat) (g : Fin m → Coordinate) (lift : Fin m → Artin → Z),
                    (∀ k : Fin m,
                      g k = Finset.sum Finset.univ (fun a : Artin => parameter (lift k a) • column a)) ∧
                    (∀ v ∈ M, ∀ (i : I) (a : Fin n →₀ Nat), leading v i a →
                      ∃ (k : Fin m) (b : Fin n →₀ Nat), leading (g k) i b ∧ b ≤ a) ∧
                    ∀ P Q : Pn,
                      let target := eT * dot P * eS * dot Q * eR
                      let v := coord target
                      let collapse := ∃ F : Pn, target = eT * dot F * eR
                      (collapse ↔ centralCoord target ∈ centralSpan) ∧
                      ∃ (q : Fin m → Pn) (r : Coordinate),
                        v = (Finset.sum Finset.univ (fun k : Fin m => q k • g k)) + r ∧
                        (∀ (i : I) (a : Fin n →₀ Nat), supported r i a →
                          ¬ ∃ (k : Fin m) (b : Fin n →₀ Nat), leading (g k) i b ∧ b ≤ a) ∧
                        (r = 0 ↔ collapse) ∧
                        (r = 0 →
                          let c := fun a : Artin => Finset.sum Finset.univ
                            (fun k : Fin m => parameter.symm (q k) * lift k a)
                          let F := Finset.sum Finset.univ (fun a : Artin => c a • artin a)
                          target = eT * dot F * eR)
  )
