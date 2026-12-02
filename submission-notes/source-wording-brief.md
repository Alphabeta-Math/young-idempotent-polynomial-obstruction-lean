# Closed all-size statement and source wording brief

## Recommended mathematical endpoint

Use the actual type-A degenerate affine Hecke algebra H_n over **C**, with commuting dots x1,...,xn, the embedded CS_n, and the author's convention s_i x_(i+1)-x_i s_i=1. One can define H_n by its generators-and-relations quotient and construct representations to refute identities; the statement must not substitute a selected finite representation for the algebra. A faithful concrete realization is an alternative only if the source equivalence is proved.

For each standard tableau U, define the declared normalized row-column idempotent

    e_U^rc = (1/h_shape(U)) (sum_(r in Row(U)) r)
                              (sum_(c in Col(U)) sign(c)c).

Define `RowColumnCollapse : Prop` as the **closed** proposition

    For every natural n, every standard tableaux T,S,R on {1,...,n}
    with shape(T) ⋖ shape(S) ⋖ shape(R) in increasing dominance,
    and every P,Q in C[x1,...,xn],
    there exists F in C[x1,...,xn] such that
    e_T^rc P(x) e_S^rc Q(x) e_R^rc = e_T^rc F(x) e_R^rc in H_n.

Here both `⋖` are actual covers: no partition of n lies strictly between their endpoints. Do not replace them by arbitrary dominance inequalities or only validate one chain. Include every size; the absence of such triples for tiny n makes those cases vacuous. No degree bound, central specialization, denominator, or hidden condition on P,Q/F appears.

The official declaration is simply, schematically:

    namespace OMA.S_mo_469530
    -- complete pure definitions above
    theorem main : RowColumnCollapse := by sorry
    end OMA.S_mo_469530

This has no ambient field, algebra, tableau, idempotent-family, or operator parameters to be implicitly universally closed by `type_of% @main`. Stronger general-field/parameter theorems can be used internally but should not replace the original complex-algebra target. The proof negates this full proposition using n=4; the official positive statement is not the finite obstruction itself.

## Convention disclosure

The source says “Young idempotents (one for each standard Young tableau)” without an explicit formula. Normalized row-column is a standard, disclosed reading, not a formula printed by the author. The principal alternative is the seminormal primitive orthogonal family from the Jucys–Murphy spectral recursion. Define its **separate** all-size `SeminormalCollapse` and prove a separate companion negation if desired. Do not conjoin both conventions in main and present that stronger conjunction as verbatim original, and do not quantify over arbitrary primitive-projector families. If the public registration chooses another convention, make that choice equally explicit.

Suggested statement header:

> Source: Fan Zhou, “How to multiply dots with Young idempotents in the degenerate affine Hecke algebra (type A)”, MathOverflow469530,19April2024, https://mathoverflow.net/questions/469530; source text CC BY-SA4.0. This formalizes the displayed general polynomial-collapse question at every size over C. The source does not fix a tableau-idempotent formula; here Young idempotents mean normalized row-symmetrizer times column-antisymmetrizer. A separate companion result treats seminormal primitive idempotents. Dots satisfy the author's documented convention s_i x_(i+1)-x_i s_i=1. The existential F is an ordinary polynomial of unrestricted degree. The statement makes no claim about rational localization or the unspecified Koszul program described after the examples.

The n=3 examples do not distinguish the two conventions: the sign-to-trivial corner has no nonzero filtered element of degree≤2. Thus they cannot be cited as evidence that the author chose row-column. This is not an error in those examples.

## Suggested abstract/PR outcome wording

> Fan Zhou asked whether an inserted Young idempotent can always be absorbed into a polynomial between the two outer Young idempotents in the type-A degenerate affine Hecke algebra. We give a negative answer for normalized row-column Young idempotents, using standard tableaux of the saturated chain (2,1,1)<(2,2)<(3,1) and P=Q=x1. Every nonzero collapsed sandwich has PBW degree at least3, while the inserted-projector product has degree2. A separate exact certificate gives the same negative conclusion for seminormal primitive idempotents. The formal target retains all sizes, tableaux, polynomials and polynomial degrees; the proof supplies a four-strand counterexample.

If the companion has not yet been formally checked, say it is an independently verified companion calculation and do not label it Lean-certified. Describe each verification layer at its actual completed level.

## Later work and attribution

Fan Zhou's arXiv:2605.09261v1,10May2026, pp2–4, proves nil-Koszulity/BGG statements for particular quotients of cyclotomic affine-Hecke blocks via KLR/Soergel. Disclose this related progress, but do not say it proves/refutes the unrestricted polynomial-collapse assertion. The original tail leaves the intended subalgebra undefined, so our counterexample does not settle its grading, quadraticity or Koszulity.

Ian Xiao's applicable contribution is the string-diagram/parabolic-projector viewpoint: the S3 sign and trivial projectors force an alternating degree-three factor, whereas the middle projector allows a degree-two path. State actual dependencies exactly. Do not claim his generalized Mackey theorem is essential, that every group-dot category is the Hecke category, or that an upstream theorem was reused in Lean if only its language or elementary special case was used. The proof's substantive parabolic calculation can be useful without such stronger attribution.

## Confirmed source issue and disposition

MO469530, “Some further observations”, infers from e_T f e_S=0 for symmetric f that P can be considered modulo the positive symmetric ideal. Literally in the full algebra this is false: e_T(fg)e_S=f(e_T g e_S), generally nonzero. The existing n=3 leading-symbol certificate in evidence/target-selection/source-review/symmetric-ideal-leading-certificate.json records a concrete failure for row-column, column-row and seminormal conventions. Use a finite module basis over the symmetric centre or a genuine central-specialized representation instead. The PBW counterexample needs neither the false quotient inference nor any source typo.
