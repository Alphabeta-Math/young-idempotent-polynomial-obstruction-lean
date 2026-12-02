# Recommended target: MO469530

Draft assessment, 2 December 2026. This is target selection and a checked English argument, not Lean verification or a publication claim.

**Recommendation:** Fan Zhou's polynomial-sandwich question in the type-A degenerate affine Hecke algebra, [LeftToSolve mo-469530](https://lefttosolve.com/p/mo-469530), [original MathOverflow question](https://mathoverflow.net/questions/469530), posted 19 April 2024.

## Exact question and resolution

For standard tableaux T,S,R whose shapes form a saturated dominance chain λ<μ<ν, must arbitrary dot polynomials P,Q admit a polynomial F such that

    e_T P(x) e_S Q(x) e_R = e_T F(x) e_R ?

The answer is **no**. Take n=4, P=Q=x₁, and tableaux with rows

    T = (1 4; 2; 3),    S = (1 2; 3 4),    R = (1 2 3; 4).

Their shapes (2,1,1)<(2,2)<(3,1) are consecutive in dominance. For normalized row-symmetrizer times column-antisymmetrizer Young idempotents, every nonzero e_T F e_R has PBW degree at least three, whereas e_T x₁ e_S x₁ e_R has degree exactly two. Therefore no F of any degree exists. The complete argument is in [PROOF.md](PROOF.md).

The same tableaux and dots also yield a separately checked all-polynomial obstruction for seminormal primitive orthogonal idempotents. Exact rational certificates cover reversed column-row symmetrizers as well. The original question does not specify its idempotent convention; these conventions are distinguished, rather than silently identified. The row-column proof works for either sign of the Hecke cross relation. The finite seminormal certificate uses the author's documented sign explicitly.

This completely resolves the displayed universal polynomial-existence question negatively. The source also asks broadly for useful multiplication rules and describes an unspecified subalgebra expected to be Koszul. We do not claim to classify every solvable sandwich or settle that unspecified algebra's properties. A general finite module-membership procedure over the symmetric centre is given in PROOF.md; it retains central coefficients and does not replace polynomials with central rational functions.

## Unresolved-status evidence

The saved primary-source question has answer_count=0 and is_answered=false; complete answer and comment endpoint responses are empty with has_more=false. The fresh LeftToSolve response has category=unformalized, no Lean statement and solution=null. An exact-ID, all-state GitHub pull-request search in lefttosolve2/open-math-agents returned no results. Receipts are in status/ and source-review/.

Exact-ID/title/phrase and author/later-work searches found no existing resolution of this identity. The source review includes Fan Zhou's arXiv:2605.09261v1 (10 May 2026), *BGG resolutions, Koszulity, and stratifications, part II: the Jacobi–Trudi algebra*. Its introductory theorems concern a particular cyclotomic block and a further quasihereditary quotient, with KLR/Soergel constructions. The reviewed text does not assert the unrestricted Young-idempotent polynomial-collapse statement. This is relevant later progress on the motivation and is disclosed in the source review.

These observations support treating the concrete question as publicly unresolved at selection time; no bounded search can certify absence of all prior or unpublished solutions. The website's unformalized badge alone is not our evidence of mathematical openness.

## Confidence and theory connection

Confidence in the negative answer is high: there is a short global PBW proof, an independently checked degree-two group coefficient, and independent exact polynomial-action calculations excluding arbitrary-degree F in a genuine representation. The representation calculation is not a search over a bounded degree. No Lean compilation for this new target has been performed.

The useful parabolic mechanism is S₃⊂S₄: alternating and trivial parabolic projectors force a degree-three alternating polynomial, while the middle Young projector supports a nonzero degree-two path. This is a natural place for Ian Xiao's dot/projector string diagrams and parabolic factorization. The present argument uses this concrete structure; it does not claim that a general Mackey theorem is necessary or that the diagrammatic formalization has already been written.

## Source corrections and retained distinctions

The source's inference in “Some further observations” from e_T f e_S=0 for symmetric f to reduction of arbitrary P modulo the positive symmetric ideal is false if read as an identity in the full algebra. For example, in the source's n=3 chain, the PBW leading identity coefficient of e_T x₁ e_S is nonzero; multiplying by the symmetric polynomial x₁+x₂+x₃ remains nonzero. A valid replacement is to keep a finite basis **over** the symmetric centre. Exact coefficients and the source locator are retained in source-review/scope-and-status-review.md and symmetric-ideal-leading-certificate.json. A central specialization remains valid for producing a counterexample in a representation.

The source's displayed n=3 degree-two examples are not errors: the relevant full sign-to-trivial corner vanishes below degree three, so both sides are zero. They do not distinguish the competing Young-idempotent conventions.

The consulted Lascoux arXiv:1011.5815v1, PDF p1, prints a Vandermonde index range including i=j; the intended range is i<j. This is a local display typo, not a defect in the intended theorem. The page image and precise record are retained in source-review/. Other confirmed incidental errors found while excluding previous candidate problems, together with their dispositions, are retained in screening-notes/; none is being offered as a new problem resolution.

## Evidence and next boundary

The evidence directory contains original status responses, source reviews, exact certificate programs and outputs, independent proof reviews, and a SHA256 manifest. Existing workflow-engine modifications were left untouched. This selection work creates no GitHub repository, PDF, Lean workflow, or submission.
