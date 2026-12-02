import MackeyDiagrams.AlgebraDot
import Proofs.FailureForNormalizedRowColumnIdempotents
import Proofs.ParabolicSandwichFactorization

set_option maxHeartbeats 2000000

theorem EvaluatedRegularModuleNoncollapse : (
let presentation := _root_.DegenerateAffineHeckeAlgebra.{0} 4
let H := RingCon.Quotient (TwoSidedIdeal.ringCon presentation.1)
let Pol := MvPolynomial (Fin 4) Complex
let x := fun i : Fin 4 =>
  presentation.2.1 (FreeAlgebra.ι Complex (Sum.inl i : Sum (Fin 4) (Fin 3)))
let s := fun i : Fin 3 =>
  presentation.2.1 (FreeAlgebra.ι Complex (Sum.inr i : Sum (Fin 4) (Fin 3)))
let Shape := { d : YoungDiagram // YoungDiagram.card d = 4 }
let Std := fun d : Shape =>
  { U : _root_.StandardYoungTableau.1 4 d // _root_.StandardYoungTableau.2.1 4 d U }
let layout := fun (d : Shape) (U : Std d) (positions : Fin 4 → Nat × Nat) =>
  let labeling : { c : Nat × Nat // c ∈ YoungDiagram.cells d.val } ≃ Fin 4 := U.val
  ∀ k : Fin 4, (Equiv.symm labeling k).val = positions k
let strict := @LT.lt Shape (_root_.DominanceOnPartitions 4).1.toLT
let cover := fun d e : Shape => strict d e ∧ ¬ ∃ f : Shape, strict d f ∧ strict f e
let hookProduct := fun d : Shape =>
  Finset.prod (YoungDiagram.cells d.val) (fun c =>
    (YoungDiagram.rowLen d.val c.1 - c.2) + (YoungDiagram.colLen d.val c.2 - c.1) - 1)
let W := Equiv.Perm (Fin 4)
let G : Subgroup W := ⊤
let strand : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup W) G :=
  MackeyDiagrams.ConjEmbedding.ofConjugator (1 : W) (fun _ => Subgroup.mem_top _)
let GroupAlg := MonoidAlgebra Complex G
let basisElement := fun w : W => (MonoidAlgebra.single ⟨w, Subgroup.mem_top w⟩ 1 : GroupAlg)
let sign := fun w : W => ((Units.val (Equiv.Perm.sign w) : Int) : Complex)
let transposition := fun i j : Fin 4 => basisElement (Equiv.swap i j)
let J := Finset.filter (fun w : W => w 3 = 3) Finset.univ
let t := transposition 0 3
let A := Finset.sum J (fun w => sign w • basisElement w)
let B := Finset.sum J basisElement
let labelT := ((8 : Complex)⁻¹) • ((1 + t) * A)
let labelS := ((12 : Complex)⁻¹) •
  ((1 + transposition 0 1) * (1 + transposition 2 3) *
    (1 - transposition 0 2) * (1 - transposition 1 3))
let labelR := ((8 : Complex)⁻¹) • (B * (1 - t))
let evalGroup := fun
    (e : MackeyDiagrams.Biset.Hom Complex
      (MackeyDiagrams.Biset.induction strand) (MackeyDiagrams.Biset.induction strand))
    (u : GroupAlg) =>
  MonoidAlgebra.ofCoeff (e.toLinearMap (MonoidAlgebra.coeff u))
(∀ w : G, ∃ d : MackeyDiagrams.Dot strand strand, d.element = w ∧
  ∀ u : GroupAlg,
    evalGroup (MackeyDiagrams.Diagram.eval
      (MackeyDiagrams.Diagram.upDot (R := Complex) d)) u =
      u * MonoidAlgebra.single w 1) ∧
∃ (perm : MonoidHom W H) (dot : AlgHom Complex Pol H)
    (dT dS dR : Shape) (T : Std dT) (S : Std dS) (R : Std dR),
  (∀ i : Fin 3,
    perm (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i) ∧
  (∀ i : Fin 4, dot (MvPolynomial.X i) = x i) ∧
  cover dT dS ∧ cover dS dR ∧
  layout dT T ![(0, 0), (1, 0), (2, 0), (0, 1)] ∧
  layout dS S ![(0, 0), (0, 1), (1, 0), (1, 1)] ∧
  layout dR R ![(0, 0), (0, 1), (0, 2), (1, 0)] ∧
  hookProduct dT = 8 ∧ hookProduct dS = 12 ∧ hookProduct dR = 8 ∧
  let includeGroup := MonoidAlgebra.lift Complex H G (MonoidHom.comp perm (Subgroup.subtype G))
  let rowColumn := fun (d : Shape) (U : Std d) =>
    let stabilizers := _root_.TableauRowColumnStabilizers 4 d U.val
    let rows := stabilizers.2.2.1
    let cols := stabilizers.2.2.2.1
    let sumOver := fun (p : W → Prop) (f : W → H) =>
      Finset.sum (@Finset.filter W p (Classical.decPred p) Finset.univ) f
    ((hookProduct d : Complex)⁻¹) •
      (sumOver (fun w => w ∈ rows) (fun w => perm w) *
        sumOver (fun w => w ∈ cols) (fun w => sign w • perm w))
  let r := fun a : H => LinearMap.mulRight H a
  let filled := fun d : MackeyDiagrams.AlgebraUpDot Complex strand strand =>
    r (includeGroup d.label)
  let extendsEvaluation := fun d : MackeyDiagrams.AlgebraUpDot Complex strand strand =>
    ∀ u : GroupAlg,
      includeGroup (evalGroup (MackeyDiagrams.AlgebraUpDot.eval d) u) =
        filled d (includeGroup u)
  ∃ eT eS eR : MackeyDiagrams.AlgebraUpDot Complex strand strand,
    eT.label = labelT ∧ eS.label = labelS ∧ eR.label = labelR ∧
    includeGroup eT.label = rowColumn dT T ∧
    includeGroup eS.label = rowColumn dS S ∧
    includeGroup eR.label = rowColumn dR R ∧
    extendsEvaluation eT ∧ extendsEvaluation eS ∧ extendsEvaluation eR ∧
    let openDot := fun F : Pol => r (dot F)
    let x₁ := r (x 0)
    ∀ F : Pol,
      (filled eR).comp (x₁.comp ((filled eS).comp (x₁.comp (filled eT)))) ≠
      (filled eR).comp ((openDot F).comp (filled eT))
) :=
(by
  intro presentation H Pol x s Shape Std layout strict cover hookProduct
    W G strand GroupAlg basisElement sign transposition J t A B labelT labelS labelR evalGroup
  /-
  Ian Xiao, A parabolic obstruction to polynomial collapse between Young
  idempotents, §2, "Evaluated dot and projector diagrams", p. 4.
  The evaluated diagram argument tests the two composites at 1. For the
  inputs to that argument, use the tableau labels of Theorem 1, step 1,
  equations (6)–(7), via ParabolicSandwichFactorization. The designated
  FailureForNormalizedRowColumnIdempotents supplies noncollapse for every
  F through the manuscript's alternative coinvariant proof in §3.1.
  https://github.com/Alphabeta-Math/young-idempotent-polynomial-obstruction-lean/blob/main/english/young-idempotent-polynomial-obstruction.tex

  The owner calculus supplies the group and linear dot evaluations on the
  trivial-lower-group strand. The polynomial right multiplications belong
  to the enlarged Hecke regular module, with the filled labels transported
  by the group-algebra homomorphism. The Lean adapters below reconcile the
  suppliers' generator and hook conventions and identify their tableaux
  by inverse label coordinates.

  Fan Zhou, MathOverflow 469530, "Some further observations", infers
  vanishing on the positive-degree symmetric ideal from vanishing on
  symmetric polynomials. Manuscript §4 gives the nonzero leading identity
  coefficient (x₁ - 2*x₂ + x₃)/18 for the three-strand sandwich with x₁.
  Multiplying it by x₁ + x₂ + x₃ preserves its nonvanishing by PBW.
  The all-degree supplier uses the actual coinvariant representation,
  independently of that inference.
  https://mathoverflow.net/questions/469530
  -/
  have trivialLower (h : (⊥ : Subgroup W)) : strand.toHom h = 1 := by
    have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.property)
    rw [hh, map_one]
  have evalLabel (d : MackeyDiagrams.AlgebraUpDot Complex strand strand)
      (u : GroupAlg) : evalGroup d.eval u = u * d.label := by
    change MonoidAlgebra.ofCoeff (d.eval.toLinearMap (MonoidAlgebra.coeff u)) = _
    rw [MackeyDiagrams.AlgebraUpDot.eval_apply, MonoidAlgebra.ofCoeff_coeff,
      MonoidAlgebra.ofCoeff_coeff]
  constructor
  · intro w
    let d : MackeyDiagrams.Dot strand strand :=
      ⟨w, fun h => by rw [trivialLower h, one_mul, mul_one]⟩
    refine ⟨d, rfl, ?_⟩
    intro u
    rw [← MackeyDiagrams.AlgebraUpDot.eval_ofGroupDot (R := Complex) d, evalLabel]
    rfl
  · obtain ⟨hUniversal, perm, dot, dT, dS, dR, T, S, R, ⟨hPerm, hDot⟩,
        hCoverTS, hCoverSR, hLayoutT, hLayoutS, hLayoutR, hNoncollapse⟩ :=
      FailureForNormalizedRowColumnIdempotents
    clear hUniversal
    have permAdjacent (i : Fin 3) :
        perm (Equiv.swap (Fin.castSucc i) (Fin.succ i)) = s i := hPerm i
    obtain ⟨g, hg, hLabels, hFactor⟩ := ParabolicSandwichFactorization
    clear hFactor
    obtain ⟨T', S', R', hStdT', hStdS', hStdR', hLayoutT', hLayoutS', hLayoutR',
      hHooksT', hHooksS', hHooksR', hLabelT', hLabelS', hLabelR'⟩ := hLabels
    clear hStdT' hStdS' hStdR'
    have hMaps : g = perm := by
      apply MonoidHom.eq_of_eqOn_denseM (Equiv.Perm.mclosure_swap_castSucc_succ 3)
      rintro _ ⟨i, rfl⟩
      exact (hg i).trans (permAdjacent i).symm
    subst g
    have hooksAgree (d : Shape) : hookProduct d = ParabolicSandwich.hookProduct d := by
      change Finset.prod d.val.cells _ = Finset.prod d.val.cells _
      apply Finset.prod_congr rfl
      intro c hc
      have hm : (c.1, c.2) ∈ d.val := (YoungDiagram.mem_cells c).mp hc
      have hr := YoungDiagram.mem_iff_lt_rowLen.mp hm
      have hc' := YoungDiagram.mem_iff_lt_colLen.mp hm
      change (d.val.rowLen c.1 - c.2) + (d.val.colLen c.2 - c.1) - 1 =
        1 + (d.val.rowLen c.1 - (c.2 + 1)) + (d.val.colLen c.2 - (c.1 + 1))
      omega
    let rc := fun (d : Shape) (U : StandardYoungTableau.1 4 d) =>
      ((ParabolicSandwich.hookProduct d : Complex)⁻¹) •
        ((Finset.sum (ParabolicSandwich.rowPerms d U) fun w => perm w) *
          Finset.sum (ParabolicSandwich.colPerms d U) fun w => sign w • perm w)
    let rowColumn := fun (d : Shape) (U : Std d) =>
      let stabilizers := TableauRowColumnStabilizers 4 d U.val
      let rows := stabilizers.2.2.1
      let cols := stabilizers.2.2.2.1
      let sumOver := fun (p : W → Prop) (f : W → H) =>
        Finset.sum (@Finset.filter W p (Classical.decPred p) Finset.univ) f
      ((hookProduct d : Complex)⁻¹) •
        (sumOver (fun w => w ∈ rows) (fun w => perm w) *
          sumOver (fun w => w ∈ cols) (fun w => sign w • perm w))
    -- Every cell is the inverse image of its label. Thus the full inverse
    -- layout determines the shape and then the labeling on that shape.
    have identify (d e : Shape) (U : Std d) (V : StandardYoungTableau.1 4 e)
        (pos : Fin 4 → Nat × Nat) (hU : layout d U pos)
        (hV : (fun k : Fin 4 => (V.symm k).val) = pos) :
        hookProduct d = ParabolicSandwich.hookProduct e ∧ rowColumn d U = rc e V := by
      let u : { c : Nat × Nat // c ∈ d.val.cells } ≃ Fin 4 := U.val
      let v : { c : Nat × Nat // c ∈ e.val.cells } ≃ Fin 4 := V
      have sameCell (k : Fin 4) : (u.symm k).val = (v.symm k).val :=
        (hU k).trans (congrFun hV k).symm
      have sameShape : d = e := by
        apply Subtype.ext
        apply YoungDiagram.ext
        apply Finset.ext
        intro c
        constructor
        · intro hc
          obtain ⟨k, hk⟩ := u.symm.surjective ⟨c, hc⟩
          have h : (v.symm k).val = c :=
            (sameCell k).symm.trans (congrArg Subtype.val hk)
          rw [← h]
          exact (v.symm k).property
        · intro hc
          obtain ⟨k, hk⟩ := v.symm.surjective ⟨c, hc⟩
          have h : (u.symm k).val = c := (sameCell k).trans (congrArg Subtype.val hk)
          rw [← h]
          exact (u.symm k).property
      subst e
      have sameInverse : u.symm = v.symm :=
        Equiv.ext fun k => Subtype.ext (sameCell k)
      have sameLabeling : U.val = V :=
        congrArg Equiv.symm sameInverse
      subst V
      refine ⟨hooksAgree d, ?_⟩
      let numerator : H :=
        (Finset.sum (ParabolicSandwich.rowPerms d U.val) fun w => perm w) *
          Finset.sum (ParabolicSandwich.colPerms d U.val) fun w => sign w • perm w
      exact congrArg (fun n : Nat => ((n : Complex)⁻¹) • numerator) (hooksAgree d)
    obtain ⟨hHooksT, hRowT⟩ :=
      identify dT ParabolicSandwich.shapeT T T' _ hLayoutT hLayoutT'
    obtain ⟨hHooksS, hRowS⟩ :=
      identify dS ParabolicSandwich.shapeS S S' _ hLayoutS hLayoutS'
    obtain ⟨hHooksR, hRowR⟩ :=
      identify dR ParabolicSandwich.shapeR R R' _ hLayoutR hLayoutR'
    refine ⟨perm, dot, dT, dS, dR, T, S, R, permAdjacent, hDot,
      hCoverTS, hCoverSR, hLayoutT, hLayoutS, hLayoutR,
      hHooksT.trans hHooksT', hHooksS.trans hHooksS', hHooksR.trans hHooksR', ?_⟩
    let includeGroup :=
      MonoidAlgebra.lift Complex H G (MonoidHom.comp perm (Subgroup.subtype G))
    have includeBasis (w : W) : includeGroup (basisElement w) = perm w := by
      change MonoidAlgebra.lift Complex H G (MonoidHom.comp perm (Subgroup.subtype G))
        (MonoidAlgebra.single ⟨w, Subgroup.mem_top w⟩ 1) = perm w
      rw [MonoidAlgebra.lift_single, one_smul]
      rfl
    have includeTransposition (i j : Fin 4) :
        includeGroup (transposition i j) = perm (Equiv.swap i j) :=
      includeBasis (Equiv.swap i j)
    have includeA : includeGroup A = Finset.sum J (fun w => sign w • perm w) := by
      change includeGroup (Finset.sum J _) = _
      simp only [map_sum, map_smul, includeBasis]
    have includeB : includeGroup B = Finset.sum J (fun w => perm w) := by
      change includeGroup (Finset.sum J _) = _
      simp only [map_sum, includeBasis]
    have labelImageT : includeGroup labelT = rowColumn dT T := by
      rw [hRowT]
      change _ = rc ParabolicSandwich.shapeT T'
      rw [show rc ParabolicSandwich.shapeT T' =
        ((8 : Complex)⁻¹) • ((1 + perm (Equiv.swap (0 : Fin 4) 3)) *
          Finset.sum J (fun w => sign w • perm w)) from hLabelT']
      simp only [labelT, t, map_smul, map_mul, map_add, map_one, includeTransposition, includeA]
    have labelImageS : includeGroup labelS = rowColumn dS S := by
      rw [hRowS]
      change _ = rc ParabolicSandwich.shapeS S'
      rw [show rc ParabolicSandwich.shapeS S' = ((12 : Complex)⁻¹) •
        ((1 + perm (Equiv.swap (0 : Fin 4) 1)) * (1 + perm (Equiv.swap (2 : Fin 4) 3)) *
          (1 - perm (Equiv.swap (0 : Fin 4) 2)) * (1 - perm (Equiv.swap (1 : Fin 4) 3)))
        from hLabelS']
      simp only [labelS, map_smul, map_mul, map_add, map_sub, map_one, includeTransposition]
    have labelImageR : includeGroup labelR = rowColumn dR R := by
      rw [hRowR]
      change _ = rc ParabolicSandwich.shapeR R'
      rw [show rc ParabolicSandwich.shapeR R' =
        ((8 : Complex)⁻¹) • ((Finset.sum J (fun w => perm w)) *
          (1 - perm (Equiv.swap (0 : Fin 4) 3))) from hLabelR']
      simp only [labelR, t, map_smul, map_mul, map_sub, map_one, includeTransposition, includeB]
    let linearDot (label : GroupAlg) : MackeyDiagrams.AlgebraUpDot Complex strand strand :=
      ⟨label, fun h => by rw [trivialLower h, ← MonoidAlgebra.one_def, one_mul, mul_one]⟩
    let eT := linearDot labelT
    let eS := linearDot labelS
    let eR := linearDot labelR
    have transport (d : MackeyDiagrams.AlgebraUpDot Complex strand strand)
        (u : GroupAlg) :
        includeGroup (evalGroup d.eval u) = includeGroup u * includeGroup d.label := by
      rw [evalLabel, map_mul]
    refine ⟨eT, eS, eR, rfl, rfl, rfl, labelImageT, labelImageS, labelImageR,
      transport eT, transport eS, transport eR, ?_⟩
    intro openDot x₁ F h
    have atUnit := congrArg (fun L : H →ₗ[H] H => L 1) h
    change (1 : H) * includeGroup labelT * x 0 * includeGroup labelS * x 0 *
      includeGroup labelR = 1 * includeGroup labelT * dot F * includeGroup labelR at atUnit
    simp only [one_mul, labelImageT, labelImageS, labelImageR] at atUnit
    exact hNoncollapse F atUnit)

#print axioms EvaluatedRegularModuleNoncollapse
