import Proofs.FailureForNormalizedRowColumnIdempotents

noncomputable section

/-
Source: Fan Zhou, MathOverflow question 469530, 19 April 2024,
https://mathoverflow.net/questions/469530 . Question text by Fan Zhou,
CC BY-SA 4.0, https://creativecommons.org/licenses/by-sa/4.0/ .

This is the full all-size universal polynomial-collapse question over Complex.
The source does not give a formula for Young idempotents. Here the declared
convention is normalized row symmetrizer times column antisymmetrizer.
Seminormal primitive idempotents are a separate companion reading, not silently
identified with this convention. The source's unspecified Koszul program and
rational or localized polynomial collapse are not assertions of this statement.

The algebra below is the actual generators-and-relations degenerate affine
Hecke algebra, not a selected representation. Its cross relation is the author's
s_i x_(i+1) - x_i s_i = 1. Labels and cells are zero-based: Fin label 0 is the
source's label 1. The canonical permutation and polynomial maps are specified
by their generator images; those maps are unique. Their explicit existential
quantification matches the native all-size assertion and adds no freedom to
change the idempotents or evaluate in a different algebra.

Every positive size, standard tableau, pair of dominance covers, and polynomial
P and Q is retained. F is an ordinary polynomial of unrestricted degree.
The n = 4 counterexample belongs in the disproof, not in this positive target.
-/

namespace OMA.S_mo_469530

abbrev Generators (n : Nat) := Sum (Fin n) (Fin (n - 1))

abbrev Free (n : Nat) := FreeAlgebra Complex (Generators n)

def lo {n : Nat} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩

def hi {n : Nat} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩

def freeDot {n : Nat} (j : Fin n) : Free n :=
  FreeAlgebra.ι Complex (Sum.inl j : Generators n)

def freeReflection {n : Nat} (i : Fin (n - 1)) : Free n :=
  FreeAlgebra.ι Complex (Sum.inr i : Generators n)

def relators (n : Nat) : Set (Free n) :=
  let x := freeDot (n := n)
  let s := freeReflection (n := n)
  {r |
    (∃ i j : Fin n, r = x i * x j - x j * x i) ∨
    (∃ i : Fin (n - 1), r = s i ^ 2 - 1) ∨
    (∃ i j : Fin (n - 1), j.val = i.val + 1 ∧
      r = s i * s j * s i - s j * s i * s j) ∨
    (∃ i j : Fin (n - 1), (i.val + 1 < j.val ∨ j.val + 1 < i.val) ∧
      r = s i * s j - s j * s i) ∨
    (∃ (i : Fin (n - 1)) (j : Fin n), j ≠ lo i ∧ j ≠ hi i ∧
      r = s i * x j - x j * s i) ∨
    (∃ i : Fin (n - 1), r = s i * x (hi i) - x (lo i) * s i - 1) ∨
    (∃ i : Fin (n - 1), r = x (hi i) * s i - s i * x (lo i) - 1)}

abbrev ideal (n : Nat) : TwoSidedIdeal (Free n) := TwoSidedIdeal.span (relators n)

abbrev H (n : Nat) := RingCon.Quotient (TwoSidedIdeal.ringCon (ideal n))

def quotientMap (n : Nat) : Free n →ₐ[Complex] H n :=
  RingCon.mkₐ Complex (TwoSidedIdeal.ringCon (ideal n))

def x (n : Nat) (j : Fin n) : H n := quotientMap n (freeDot j)

def s (n : Nat) (i : Fin (n - 1)) : H n := quotientMap n (freeReflection i)

abbrev Pol (n : Nat) := MvPolynomial (Fin n) Complex

abbrev W (n : Nat) := Equiv.Perm (Fin n)

def adjacent (n : Nat) (i : Fin (n - 1)) : W n := Equiv.swap (lo i) (hi i)

def onGenerators (n : Nat) (perm : W n →* H n) (dot : Pol n →ₐ[Complex] H n) : Prop :=
  (∀ i : Fin (n - 1), perm (adjacent n i) = s n i) ∧
  (∀ j : Fin n, dot (MvPolynomial.X j) = x n j)

abbrev Shape (n : Nat) := {d : YoungDiagram // YoungDiagram.card d = n}

abbrev Cell {n : Nat} (d : Shape n) :=
  {c : Nat × Nat // c ∈ YoungDiagram.cells d.val}

abbrev Tableau (n : Nat) (d : Shape n) := Cell d ≃ Fin n

def IsStandard (n : Nat) (d : Shape n) (U : Tableau n d) : Prop :=
  (∀ (i j : Nat) (h : (i, j) ∈ YoungDiagram.cells d.val)
      (hr : (i, Nat.succ j) ∈ YoungDiagram.cells d.val),
    U ⟨(i, j), h⟩ < U ⟨(i, Nat.succ j), hr⟩) ∧
  (∀ (i j : Nat) (h : (i, j) ∈ YoungDiagram.cells d.val)
      (hc : (Nat.succ i, j) ∈ YoungDiagram.cells d.val),
    U ⟨(i, j), h⟩ < U ⟨(Nat.succ i, j), hc⟩)

abbrev Std (n : Nat) (d : Shape n) := {U : Tableau n d // IsStandard n d U}

/- Padding row lengths by zeros makes this finite prefix test exactly the usual
dominance relation. The bound includes every nonconstant prefix of either shape.
The order and the strict-inequality orientation are the native definitions. -/
def precedes {n : Nat} (d e : Shape n) : Prop :=
  ∀ r : Fin (max (YoungDiagram.rowLens d.val).length
      (YoungDiagram.rowLens e.val).length + 1),
    Finset.sum (Finset.range r.val) (YoungDiagram.rowLen d.val) ≤
      Finset.sum (Finset.range r.val) (YoungDiagram.rowLen e.val)

def strict {n : Nat} (d e : Shape n) : Prop := precedes d e ∧ e ≠ d

def cover (n : Nat) (d e : Shape n) : Prop :=
  strict d e ∧ ¬ ∃ f : Shape n, strict d f ∧ strict f e

def rowIndex {n : Nat} {d : Shape n} (c : Cell d) : Fin (YoungDiagram.colLen d.val 0) :=
  ⟨c.val.1, YoungDiagram.mem_iff_lt_colLen.1
    (YoungDiagram.up_left_mem d.val (Nat.le_refl _) (Nat.zero_le _)
      ((YoungDiagram.mem_cells _).1 c.property))⟩

def colIndex {n : Nat} {d : Shape n} (c : Cell d) : Fin (YoungDiagram.rowLen d.val 0) :=
  ⟨c.val.2, YoungDiagram.mem_iff_lt_rowLen.1
    (YoungDiagram.up_left_mem d.val (Nat.zero_le _) (Nat.le_refl _)
      ((YoungDiagram.mem_cells _).1 c.property))⟩

def stabilizer {n : Nat} {ι : Type} (f : Fin n → ι) : Subgroup (W n) :=
  { carrier := {w | ∀ a, f (w a) = f a}
    one_mem' := fun _ => rfl
    mul_mem' := fun {w v} hw hv a => Eq.trans (hw (v a)) (hv a)
    inv_mem' := fun {w} hw a =>
      Eq.trans (Eq.symm (hw (Equiv.symm w a)))
        (congrArg f (Equiv.apply_symm_apply w a)) }

def rows {n : Nat} {d : Shape n} (U : Std n d) : Subgroup (W n) :=
  stabilizer (fun a => rowIndex (Equiv.symm U.val a))

def cols {n : Nat} {d : Shape n} (U : Std n d) : Subgroup (W n) :=
  stabilizer (fun a => colIndex (Equiv.symm U.val a))

noncomputable def rowColumn (n : Nat) (perm : W n →* H n) (d : Shape n)
    (U : Std n d) : H n :=
  let sumOver := fun (p : W n → Prop) (f : W n → H n) =>
    Finset.sum (@Finset.filter (W n) p (Classical.decPred p) Finset.univ) f
  let hooks := Finset.prod (YoungDiagram.cells d.val) (fun c =>
    (YoungDiagram.rowLen d.val c.1 - c.2) + (YoungDiagram.colLen d.val c.2 - c.1) - 1)
  ((hooks : Complex)⁻¹) •
    (sumOver (fun w => w ∈ rows U) (fun w => perm w) *
      sumOver (fun w => w ∈ cols U) (fun w =>
        ((Units.val (Equiv.Perm.sign w) : Int) : Complex) • perm w))

def Crc : Prop :=
  ∀ n : Nat, 0 < n →
    ∃ (perm : W n →* H n) (dot : Pol n →ₐ[Complex] H n),
      onGenerators n perm dot ∧
      ∀ (dT dS dR : Shape n), cover n dT dS → cover n dS dR →
        ∀ (T : Std n dT) (S : Std n dS) (R : Std n dR) (P Q : Pol n),
          let eT := rowColumn n perm dT T
          let eS := rowColumn n perm dS S
          let eR := rowColumn n perm dR R
          ∃ F : Pol n, eT * dot P * eS * dot Q * eR = eT * dot F * eR


end OMA.S_mo_469530

def NativeCrc : Prop :=
let presentation := fun n : Nat => _root_.DegenerateAffineHeckeAlgebra.{0} n
let H := fun n : Nat => RingCon.Quotient (TwoSidedIdeal.ringCon (presentation n).1)
let Pol := fun n : Nat => MvPolynomial (Fin n) Complex
let W := fun n : Nat => Equiv.Perm (Fin n)
let x := fun (n : Nat) (j : Fin n) =>
  (presentation n).2.1 (FreeAlgebra.ι Complex (Sum.inl j : Sum (Fin n) (Fin (n - 1))))
let s := fun (n : Nat) (i : Fin (n - 1)) =>
  (presentation n).2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin n) (Fin (n - 1))))
let adjacent := fun (n : Nat) (i : Fin (n - 1)) =>
  Equiv.swap
    (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩ : Fin n)
    (⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ : Fin n)
let onGenerators := fun (n : Nat) (perm : MonoidHom (W n) (H n))
    (dot : AlgHom Complex (Pol n) (H n)) =>
  (∀ i : Fin (n - 1), perm (adjacent n i) = s n i) ∧
  (∀ j : Fin n, dot (MvPolynomial.X j) = x n j)
let Shape := fun n : Nat => { d : YoungDiagram // YoungDiagram.card d = n }
let Std := fun (n : Nat) (d : Shape n) =>
  { U : _root_.StandardYoungTableau.1 n d // _root_.StandardYoungTableau.2.1 n d U }
let cover := fun (n : Nat) (d e : Shape n) =>
  let order := (_root_.DominanceOnPartitions n).1
  let strict := @LT.lt (Shape n) order.toLT
  strict d e ∧ ¬ ∃ f : Shape n, strict d f ∧ strict f e
let rowColumn := fun (n : Nat) (perm : MonoidHom (W n) (H n))
    (d : Shape n) (U : Std n d) =>
  let stabilizers := _root_.TableauRowColumnStabilizers n d U.val
  let rows := stabilizers.2.2.1
  let cols := stabilizers.2.2.2.1
  let sumOver := fun (p : W n → Prop) (f : W n → H n) =>
    Finset.sum (@Finset.filter (W n) p (Classical.decPred p) Finset.univ) f
  let hooks := Finset.prod (YoungDiagram.cells d.val) (fun c =>
    (YoungDiagram.rowLen d.val c.1 - c.2) + (YoungDiagram.colLen d.val c.2 - c.1) - 1)
  ((hooks : Complex)⁻¹) •
    (sumOver (fun w => w ∈ rows) (fun w => perm w) *
      sumOver (fun w => w ∈ cols) (fun w =>
        ((Units.val (Equiv.Perm.sign w) : Int) : Complex) • perm w))
let Crc : Prop :=
  ∀ n : Nat, 0 < n →
    ∃ (perm : MonoidHom (W n) (H n)) (dot : AlgHom Complex (Pol n) (H n)),
      onGenerators n perm dot ∧
      ∀ (dT dS dR : Shape n), cover n dT dS → cover n dS dR →
        ∀ (T : Std n dT) (S : Std n dS) (R : Std n dR) (P Q : Pol n),
          let eT := rowColumn n perm dT T
          let eS := rowColumn n perm dS S
          let eR := rowColumn n perm dR R
          ∃ F : Pol n, eT * dot P * eS * dot Q * eR = eT * dot F * eR
Crc

example : OMA.S_mo_469530.Crc = NativeCrc := by
  rfl

end
