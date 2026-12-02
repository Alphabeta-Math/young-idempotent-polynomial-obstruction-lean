# Bounded Step2 route advice

Recommend the actual presented Hecke algebra plus the fixed integral24-dimensional representation, using the cyclic-commutant lemma below for all polynomial degrees. This avoids formalizing PBW, divided differences, a coinvariant basis theorem or Groebner reduction. It is an adaptation of the manuscript's finite representation certificate: the representation must satisfy every defining relation and be connected to the actual tableaux/idempotent definitions. The quotient representation need not be faithful.

This is route advice from source/API inspection, not a Lean completion claim. No Lean invocation, upstream rebuild, workflow/state change, remote write or native_decide was performed. The allowed directory contains only this report/API inventory. At inspection time the new repository's English TeX had not yet been copied; the exact user/engine request in state.json, archived source question and independently checked coefficient certificate provide the scope. The prebuilt Mathlib source was inspected at commit65d730f7150f21fdfa32f3e73a3f549c1f96a0e9, matching lakefile.toml and Lean4.36.0-rc2.

## 1. Fix the actual all-size source algebra

A clean, genuine standard presentation avoiding a missing type-A Coxeter-to-S_n bridge uses one group symbol u_sigma for EVERY sigma in Equiv.Perm(Fin n), together with n dots. Define

    Gen n := Fin n ⊕ Equiv.Perm (Fin n)
    FA n := FreeAlgebra ℂ (Gen n)
    H n := RingQuot (HeckeRel n)

where the inductive relation has constructors

- u_1 = 1 and u_sigma*u_tau = u_(sigma*tau);
- x_i*x_j = x_j*x_i;
- u_s*x_(i+1) = x_i*u_s + 1, for adjacent transposition s=(i,i+1);
- u_s*x_j = x_j*u_s when j differs from i and i+1.

These are the usual group-algebra-plus-dots presentation of the type-A degenerate affine Hecke algebra with EXACT source sign. Coxeter relations follow immediately from group-symbol multiplication. Use adjacent-index subtype {i : Fin n // i.val+1<n}; n=0 and n=1 then need no exceptional fabricated generator. Define the quotient generators via RingQuot.mkAlgHom. Group symbols form a MonoidHom by the two group relation constructors, and MonoidAlgebra.lift gives the actual map from ℂ[S_n]. Row/column symmetrizers live in that genuine map, not arbitrary supplied matrices.

This presentation is larger than the adjacent-generators-only presentation but avoids a substantial absent library connection. Pinned Mathlib has abstract CoxeterSystem.lift, but the source explicitly lists construction of type-A permutation Coxeter systems as TODO; no ready Equiv.Perm(Fin n) type-A Coxeter-system instance was found. The adjacent transpositions generate S_n (Equiv.Perm.mclosure_swap_castSucc_succ); generation alone is not the missing presentation theorem. Do not silently identify an abstract Coxeter quotient with S_n without proving that bridge.

Exact lift pattern: first FreeAlgebra.lift ℂ generatorImages, then RingQuot.liftAlgHom ℂ applied to that AlgHom and the proof that each HeckeRel constructor maps to an equality. The latter proof is constructor elimination and the checked finite relations. The generator image theorem follows from RingQuot.liftAlgHom_mkAlgHom_apply and FreeAlgebra.lift_ι_apply.

## 2. Close the full source statement before specializing

Define all-size standard tableaux and dominance, and all-size row-column/seminormal formulas. Suggested finite shape encoding: weakly decreasing lengths Fin n→Fin(n+1) with total n. Its cells are pairs of bounded row/column indices below the row length. A standard tableau is a bijective labeling of its cells by Fin n, strictly increasing along each row and column. This represents all partitions/tableaux including the empty shape; conversion to Mathlib YoungDiagram.ofRowLens is optional.

Important: Mathlib YoungDiagram's built-in order is cell inclusion, NOT dominance. On equal-cardinality diagrams it cannot encode the question's order. Define dominance by row-prefix sums and define a cover by strict dominance plus absence of an intermediate shape. The finite bounded shape encoding permits a direct decidable n4 cover check over625 candidate length vectors. Mathlib has YoungDiagram, rowLen, rowLen_anti, rowLens and SemistandardYoungTableau; it does not supply the standard-tableau/group-idempotent/dominance package needed here.

For a tableau define row/column subgroups of Equiv.Perm(Fin n) by preservation of its row/column label sets. Define normalized row-column e_T as (sum_rows u_sigma)*(sum_columns sign(tau)u_tau) divided by its hook product. Define standard seminormal e_T by the Jucys-Murphy/addable-content spectral product over prefixes; explicitly exclude the actual content from each denominator product. Do not quantify over arbitrary primitive idempotents.

State two CLOSED positive propositions, each quantifying over every n, valid standard T,S,R, the two dominance covers, and arbitrary P,Q:MvPolynomial(Fin n)ℂ, and concluding existence of F with the displayed equality in H n. Prove the two negations separately, or their conjunction. Merely negating a conjunction would not prove both conventions fail. The fixed n4 T=(14;2;3), S=(12;34), R=(123;4), P=Q=X0 then specializes each proposition.

The disproof needs kernel-proved agreement of these generic formulas at the three n4 tableaux with the concrete products below. It does not require PBW or a classification of every primitive idempotent. If the translated English statement includes additional global idempotence/orthogonality theorems, those are genuine extra proof obligations; Mathlib has no general Young-symmetrizer theorem to cite. Their truth must not be installed as fields or axioms. At a minimum the actual n4 idempotence follows from the finite product identities. Use the usual formulas to define the all-n conventions, rather than replacing them by supplied constants.

## 3. MvPolynomial evaluation into a noncommutative algebra

Pinned MvPolynomial.aeval and eval₂Hom require a COMMUTATIVE target. Calling them directly with H n or a matrix algebra is not valid.

Use DotAlg := Algebra.adjoin ℂ (Set.range dot) inside H n. Establish pairwise dot commutation from the quotient relations, apply Algebra.isMulCommutative_adjoin, and open scoped IsMulCommutative locally so the subtype receives its CommRing instance. Evaluate into DotAlg using MvPolynomial.aeval, then compose its Subalgebra.val AlgHom to H n. Do the same for matrices, or prove compatibility by MvPolynomial.induction_on using constants, addition and multiplication by X. This proves that the quotient representation sends the actual source polynomial to its evaluation in the dot matrices.

Avoid a new custom noncommutative polynomial evaluator unless this standard adjoin route fails concretely. Algebra.commute_of_mem_adjoin_of_forall_mem_commute and Commute.pow_right/mul_right/add_right supply the matrix commutation facts needed below.

## 4. Finite representation and the cyclic-commutant lemma

Use data/raw-generators.json: four sparse integral Z_i and three integral S_i, with source dots X_i=-Z_i. The source relation is

    S_i*(-Z_(i+1)) - (-Z_i)*S_i = I.

The JSON records Python checks, not Lean proof. Define the seven actual integer matrices and prove the required group/dot/cross relations in Lean. Rational/complex casting follows via RingHom.mapMatrix. The group-symbol presentation also requires a genuine S4→*Matrix24 representation; proving only three Coxeter relations and then assuming a Perm map is insufficient.

A bounded construction of that group hom avoids a full generic Coxeter theorem: choose canonical words for the24 permutations and their actual products of the S_i. Check f(1)=I and the72 identities

    f(s_i*sigma)=S_i*f(sigma), i:Fin3, sigma:S4.

Use Equiv.Perm.mclosure_swap_castSucc_succ and submonoid-closure induction to deduce f(sigma*tau)=f(sigma)*f(tau). The finite identities can be checked over integer matrices. This is cheaper and clearer than576 unrelated group multiplication checks. Another valid construction is conjugating the regular24-dimensional permutation representation by an explicitly checked invertible change of basis, using Matrix.permMatrixHom; it would need new data and is not necessary unless the72 checks prove expensive. Beware permMatrix itself is contravariant; Matrix.permMatrixHom inserts inverse and is the actual hom.

The all-degree spanning proof should be the following short generic lemma, valid over any commutative field (indeed a commutative semiring suffices):

    M : I → Matrix I I K, base : I
    cyclic : ∀ i, M_i *ᵥ Pi.single base 1 = Pi.single i 1
    pairwise : ∀ i j, Commute M_i M_j
    B : Matrix I I K
    centralizes : ∀ i, Commute B M_i
    -------------------------------------------------------
    B = ∑ i, (B *ᵥ Pi.single base 1) i • M_i.

Proof: for each basis column j, B e_j=B M_j e_base=M_j B e_base. Decompose B e_base as sum_i v_i e_i, then M_j e_i=M_j M_i e_base=M_i M_j e_base=M_i e_j. Matrix.ext_of_mulVec_single closes the matrix equality. There is no dimension theorem, quotient-basis theorem or finite degree cutoff hidden here.

Instantiate I=Fin24, base=0 and M_a=Z2^a Z3^b Z4^c, with exponents from the lexicographic Artin list (0,a,b,c), a<2,b<3,c<4. The needed24 cyclic equations M_a e0=e_a are already exported and asserted by Python, but must be proved in Lean. Each is only a24-entry vector equation. Commutation of the Z_i gives pairwise M_a commutation; every polynomial in X_i=-Z_i centralizes them. Thus every complex polynomial matrix is in their COMPLEX linear span, with coefficients explicitly its zeroth column. This covers all complex polynomials of arbitrary degree, and excludes both any bounded-degree shortcut and any faithfulness assumption.

Exact APIs: Matrix.mulVec_mulVec, Matrix.ext_of_mulVec_single, Matrix.mulVec_single_one, pi_eq_sum_univ' (root namespace), Matrix.mulVec_smul and linearity of matrix mulVec. A local proof of the lemma is realistic and small; no ready theorem with this exact formulation was found.

## 5. Integral finite certificate and denominator clearing

Keep finite computations over Z. The seven raw generators are integral, as are all permutation-word matrices. Avoid repeatedly normalizing Fractions or Complex expressions in the kernel.

For row-column idempotents let t=(14), A=sum_(S123)sign(sigma)u_sigma and B=sum_(S123)u_sigma. Define the actual integer numerator products

    YT=(1+t)A, YR=B(1-t),
    YS=(1+(12))(1+(34))(1-(13))(1-(24)).

The source idempotents are YT/8,YS/12,YR/8. For any matrix C define its five entries v(C)=(C01,C02,C03,C11,C12), with zero-based indices. The integer functional is

    Lrc(C)=(-169,-209,-2,32,39) dot v(C).

Kernel-check24 equations Lrc(YT*M_a*YR)=0 and the single integer target identity

    Lrc(YT*Z1*YS*Z1*YR)=2496.

After casting to ℂ and dividing by8*12*8=768, the target is13/4, hence nonzero. There are two source dots, so X1=-Z1 introduces no target sign change. Every polynomial corner has functional zero by the cyclic span lemma and linearity.

For seminormal use J3=(13)+(23),J4=(14)+(24)+(34), and

    YT=A*(J4+3), YR=B*(3-J4),
    YS=(1+(12))*(2-J3)*(4-J4^2).

All three denominators are24. The integer functional coefficients are(-48,-62,16,8,11). Kernel-check the24 numerator polynomial equations and

    Lsn(YT*Z1*YS*Z1*YR)=4608.

After division by24^3=13824 this is1/3. These fixed products must be derived from the generic seminormal tableau formula, not posited as the definition of an otherwise disconnected n4 idempotent.

The finite certificate files in /tmp/lts-newtarget-20261202b/hecke-testing already give independently implemented exact rational matrices and direct scalar results. The raw export is hash-bound to generator source38fc110a3daa64eb6f90241cd7d5e04cf0ebdbe1f15c7b52ea4cecf50022303d. They are authoritative data-generation evidence, not Lean credit. Use generated lean literals for sparse integer matrices and kernel decide/norm_num proofs, split by relation/cyclic-column/certificate entries. Checking selected scalar entries via repeated mulVec on three basis inputs avoids expanding all576 entries of every large Young product. Do not use native_decide, trust Python, or add fields assuming the table, span or target value.

## 6. Owner theorem applicability, honestly scoped

Read actual statements, successful receipts and source/olean hashes for GroupElementDotCriterion, OneSidedTableauCosetRepresentatives and ParabolicDoubleCosetRepresentatives. Receipts have build+axiom code0, ok=true, and only propext/Classical.choice/Quot.sound for these declarations; source and actual olean hashes match.

GroupElementDotCriterion is genuinely applicable to the manuscript's regular-strand interpretation: specialize its lower subgroup to bottom, upper subgroup to top, and both conjugators to1. Every group element then intertwines, so its existential Dot clause supplies a legal group-element dot, and its evaluation clause identifies the up-dot with right multiplication by that group-algebra basis element. Finite linear combinations therefore interpret A,B and the Young numerator products as the stated regular-strand group labels. If formalizing that English diagrammatic claim, use this declaration in the proof and the evaluated identities, then the group-algebra map into H n. Its real source SHA is035f3601602965dea23921db59eb2e3be39aeb2d1ab38c9dc3fa884293ff9297; actual olean SHA36d71d81a3d084d7d46b1e988d6f9fbe6a5c4d725a7c73c64e08f19b3ce21c93.

It does NOT provide Hecke-polynomial decorations, the mixed cross relation, PBW, the polynomial span or the obstruction. Its right-multiplication operators have an opposite composition convention; preserve the source theorem's exact ordering when interpreting products. No owner theorem inspected directly shortens the core finite-matrix negative answer.

OneSidedTableauCosetRepresentatives concerns row parabolics with singleton columns and representative/coset classification. It is verified but not needed by the cyclic finite proof. ParabolicRightDiagramSpanOverCommutativeRings is a biset/diagram spanning theorem, not a Hecke-polynomial span. Importing either without a specific used conclusion would be decorative and should be avoided. The quotient-free English PBW route uses the same parabolic philosophy but still needs new DAHA PBW infrastructure; no verified owner theorem supplies it.

## Recommendation to the native coordinator

Use generic presentation/tableau/closed-statement definitions; finite group representation; quotient-lift compatibility; generic cyclic-commutant lemma; then the two integral dual certificates. These are route components, not proposed workflow state edits or newly approved IDs. Reuse existing prebuilt pinned dependencies and, only for an actually included diagrammatic source claim, the exact owner artifacts. Do not rebuild upstream merely to inspect or re-prove their receipts.

The global PBW proof is mathematically shorter on paper but substantially riskier formally: this Mathlib has no degenerate affine Hecke algebra, its PBW basis, Young symmetrizer package or associated graded identification. Formalizing those solely to avoid a finite representation would create a much larger plan. The cyclic route requires none of them and remains a disproof in the actual presented source algebra.

## Scope correction for the complete manuscript (2026-12-03)

The current English manuscript has four labelled results: Theorem1 (row-column negative answer), Lemma2 (the actual coinvariant quotient basis and operator model), Lemma3 (cyclic span), and Theorem4 (seminormal negative answer). The raw-matrix/cyclic route above proves the main negative answers after the genuine Hecke representation connection; it does not by itself verify Lemma2. In particular, checking arbitrary matrices and their cyclic columns does not establish that they describe the stated quotient Q[z1,z2,z3,z4]/(e1,e2,e3,e4), or that its divided-difference operators agree with those matrices.

For Lemma2, prove the actual quotient basis and action agreement. A local route is to identify the elementary-symmetric ideal with the triangular ideal generated by g_i=h_i(z_i,...,z4), prove that reduction of a forbidden exponent by the monic g_i decreases lexicographic exponent order, and deduce spanning by the24 Artin monomials. Independence can then use the commuting Z_i matrices: prove e_j(Z)=0, so evaluation factors through the actual coinvariant quotient, and apply any proposed linear relation to e0; the24 monomial cyclic-vector identities give the24 distinct coordinate vectors. Alternatively use a generic iterated monic-quotient construction. In either route, prove that the stated multiplication, permutation and divided-difference operators descend to the quotient and agree on the established basis with the exported matrices. These are proof obligations for the already inventoried Lemma2, not assumptions supplied by the raw data or new plan items.

The native inventory also includes PBW-proof subresults and source-precision remarks. Consequently the earlier claim that the cyclic route avoids PBW applies only to the proof of the main negative answers. It is not a claim that all labelled or inventoried results of the complete English article can be verified without their own proofs. No compilation or verification credit is asserted by this correction.
