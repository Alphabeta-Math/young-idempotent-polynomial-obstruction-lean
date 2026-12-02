# Consulted-source findings

The target paper and problem selection retain the following exact source findings. None of the incidental typos is being offered as a new problem solution. Reading limits and original screening decisions remain in the linked evidence.

## mo469530-symmetric-ideal (confirmed)

Source: https://mathoverflow.net/questions/469530. Locator: Some further observations paragraph.

Claim: From eT f eS=0 for symmetric f, arbitrary dot polynomials may be reduced modulo the positive symmetric ideal.

Evidence: For the source n3 column/hook chain, the top PBW identity coefficient of e_column*x1*e_hook is (x1-2*x2+x3)/18. Multiplying by the nonzero symmetric x1+x2+x3 stays nonzero, although their product with x1 belongs to the proposed ideal. Exact source/coefficient evidence: evidence/target-selection/source-review/symmetric-ideal-leading-certificate.json.

Correction: Retain central coefficients in a finite basis over the symmetric centre, or explicitly specialize the centre in an actual representation.

Disposition: The counterexample uses a genuine central-zero representation; it does not rely on the invalid full-algebra quotient inference.

## lascoux-vandermonde-range (confirmed)

Source: https://arxiv.org/pdf/1011.5815v1. Locator: PDF p1, Vandermonde definition.

Claim: The displayed Vandermonde product has index range 1<=i<=j<=m.

Evidence: For m>=1, a diagonal factor x_i-x_i makes the printed product zero; the usual one-variable Vandermonde is the empty product1. The inspected page/source review is recorded in evidence/target-selection/source-review/scope-and-status-review.md.

Correction: Use i<j in the product.

Disposition: Local display typo only; no claim against the intended idempotent theorem.

## mo471913-conjugation-average (confirmed)

Source: https://mathoverflow.net/questions/471913#comment1234422_471913. Locator: Comment1234422, read with the question definition P=(1/6)sum of conjugates for n3.

Claim: For shape(2,1), the displayed conjugation average is 6+4t+3c, with t,c the full transposition/three-cycle class sums.

Evidence: The initial group-algebra element (1+r)(1+s), r,s distinct transpositions, has identity coefficient1. Averaging conjugates preserves it; the printed expression has identity coefficient6.

Correction: The normalized average is 1+(2/3)t+(1/2)c; the printed expression is the unnormalized sum.

Disposition: This scalar correction preserves proportionality comparisons with the specified module character; the target already has prior solutions.

## mo242373-hook-normalization (confirmed)

Source: https://mathoverflow.net/a/242498. Locator: Hook-shape EDIT, sentence calling h_lambda*c_lambda(t) idempotents.

Claim: The hook-product multiple h*c of an unnormalized Young symmetrizer is idempotent.

Evidence: For the hook shape(2), h=2 and c=1+(12), with c^2=2c. Then (2c)^2=8c, not2c.

Correction: Normalize by c/h when c^2=h*c.

Disposition: A reciprocal-normalization typo; the answer’s substantive counterexample is not a newly unresolved problem.

## mo364633-degenerate-rectangle (confirmed)

Source: https://mathoverflow.net/questions/364633. Locator: Question, sentence saying c_prime squared is never alpha*c_prime for the stated rectangular setup.

Claim: No rectangle in the stated setup yields a quasi-idempotent c_prime.

Evidence: For a one-row rectangle with two boxes, the column group is trivial and c_prime=1+(12); its square is2*c_prime. One-column rectangles give the analogous example.

Correction: Exclude one-row and one-column rectangles when asserting this failure.

Disposition: Incidental omitted boundary cases; this does not settle the full trace computation, which already has prior proof work.

## cho-huh-nam-subdiagonal (confirmed)

Source: https://arxiv.org/pdf/1907.09722v1. Locator: Printed p5, Eq(3), matrix A(alpha).

Claim: The q0 branch is printed under j-i=1, overlapping the i<=j branch and leaving the immediate subdiagonal zero.

Evidence: At alpha=(1,1), the printed triangular determinant is q1^2. The same page’s ribbon formula is q1^2-q2. In one variable q1=2x,q2=2x^2, giving4x^2 versus2x^2. The original-page check is recorded in evidence/target-selection/screening-notes/arxiv-source-errors.md.

Correction: The subdiagonal branch should be i-j=1.

Disposition: Local display typo in arXivv1. The journal matrix was not inspected; no claim is made about that edition or the positivity conjectures.

## mo354728-twist-action (confirmed)

Source: https://mathoverflow.net/questions/354728#comment890447_354728. Locator: Comment890447, twisting formula D_g(k)=D(g^-1*k*g).

Claim: The displayed twisting is a right action and the conjugated inertia group should be g^-1*H*g.

Evidence: Composition gives (D_g)_h=D_(h*g), so g acting by D->D_g is a left action and its stabilizer is g*H*g^-1. For K the normal Klein4 in S4, choose a nontrivial character with kernel{1,(12)(34)}. Its inertia H has order8. At g=(123), actual inertia centralizes (14)(23), while the inverse-conjugate candidate centralizes (13)(24); h=(23) separates them.

Correction: Use the left action and g*H*g^-1, as in the original question.

Disposition: Error is in the comment, not the original post. The problem already has solution PR117212; see the exact scoped S4 check in the screening report.

## mo423042-brauer-square (confirmed)

Source: https://mathoverflow.net/questions/423042. Locator: Displayed Brauer-generator relation in the paragraph before Second Question.

Claim: For the usual Brauer permutation generator s_i, its square is printed as s_i.

Evidence: In the standard diagram basis of B2(delta), the identity and permutation-flip diagrams are distinct for every delta. Stacking the flip with itself gives the identity and creates no loops, so s squared equals1 and differs from s independently of delta, including parameters of a semisimple tower. The tensor flip on C2 tensor C2 illustrates this at delta=2. The post uses the ordinary s/e-generator and adjacent Jucys-Murphy convention.

Correction: The permutation-generator square is1 under that stated standard convention.

Disposition: Displayed convention/typographical issue only; it does not resolve either broad universal-construction question. The full primary question was re-read for attribution.

## mo469530-three-strand-examples (dismissed)

Source: https://mathoverflow.net/questions/469530. Locator: The three n3 examples.

Claim: Potential concern that the displayed two-dot identities are incorrect or identify a unique idempotent convention.

Evidence: In the full sign-to-trivial H3 corner every nonzero element has PBW degree at least3. Both sides of the displayed identities have degree at most2, hence are zero. This vanishing is now a registered native result, ThreeStrandExamplesVanish.

Correction: No correction to those equalities; they are valid zero identities and do not disambiguate projector conventions.

Disposition: Retained as a dismissed concern, separate from the genuine symmetric-ideal inference error.
