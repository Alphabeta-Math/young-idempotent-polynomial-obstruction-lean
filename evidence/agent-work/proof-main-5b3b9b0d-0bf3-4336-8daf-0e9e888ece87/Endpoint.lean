import Fibers
import Artin
import Division
import Criterion
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.GroupTheory.Perm.Sign

set_option maxHeartbeats 1400000 in
theorem PolynomialCollapseOverTheCentre : (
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
) :=
by
  classical
  intro n hn G presentation H x s lo hi Pn symmetry Z Artin W I artinMonomial
  -- Manuscript §4 replaces the symmetric-ideal inference in Fan Zhou,
  -- MathOverflow 469530, “Some further observations”. The manuscript gives
  -- the leading identity coefficient (X₁ - 2*X₂ + X₃)/18 of the three-strand
  -- column–hook corner; multiplying by X₁ + X₂ + X₃ leaves it nonzero by PBW.
  -- Keep symmetric polynomials as coefficients and test the original equality.
  -- https://mathoverflow.net/questions/469530
  -- The native PBW supplier uses this same quotient and these same generators.
  -- Its injective crossed-product model gives centrality from invariance
  -- under all permutations, supplying the coordinator's centrality bridge.
  refine ⟨CentreCollapse.dot n, CentreCollapse.perm n,
    DegenerateAffineHeckeAlgebra.polynomial_X Complex n,
    HeckePBW.polynomial_injective Complex n,
    DegenerateAffineHeckeAlgebra.permutation_adjacent Complex n,
    CentreCollapse.symmetricCentral n, ?_⟩
  obtain ⟨pbw,hpbw⟩ := CentreCollapse.centralPBW n (CentreCollapse.artinBasis n)
  refine ⟨CentreCollapse.artinBasis n, pbw, CentreCollapse.cardArtin n,
    CentreCollapse.cardPBW n, CentreCollapse.artinBasis_apply n, hpbw, ?_⟩
  let parameter := MvPolynomial.esymmAlgEquiv (Fin n) Complex (Fintype.card_fin n)
  refine ⟨parameter.symm, ?_⟩
  intro Partition Cell Cells Std prefixSum strictDom cover content addableContents projector
    Coordinate centralCoord coord coordOrder order supported leading
  refine ⟨?_, ?_⟩
  · intro i
    exact (parameter.symm_apply_eq.mp
      (MvPolynomial.esymmAlgEquiv_symm_apply (σ := Fin n) Complex (Fintype.card_fin n) i)).symm
  · intro rowColumn lam mu nu hlam hmu T S R
    intro eT eS eR columnSandwich centralColumn centralSpan column M
    obtain ⟨m,g,lift,hg,hm,htarget⟩ :=
      CentreCollapse.criterion (CentreCollapse.artinBasis n) pbw parameter.symm eT eR
    simp only [CentreCollapse.Lead, CentreCollapse.Division.leads_iff] at hm htarget
    refine ⟨m,g,lift,hg,hm,?_⟩
    intro P Q
    let t : CentreCollapse.H n := eT
    let s : CentreCollapse.H n := eS
    let r : CentreCollapse.H n := eR
    exact htarget (t * CentreCollapse.dot n P * s * CentreCollapse.dot n Q * r)

#print axioms PolynomialCollapseOverTheCentre
