# Final scoped source/status verdict for MO469530

**Verdict: eligible to advance as a complete negative answer to the displayed universal polynomial-collapse question, with explicit idempotent conventions and bounded novelty wording.** The reviewed source has no extra hypothesis excluded by the completed n=4 example. This verdict does not claim a resolution of the author's unspecified Koszul program.

## Exact source match

MO469530 (Fan Zhou, 19 April 2024) asks for a polynomial F satisfying e_T P e_S Q e_R=e_T F e_R for standard tableaux whose shapes form a tight length-two dominance chain. It imposes no special choice of tableau within a shape and no restriction on P,Q beyond being polynomials. The example T=(14,2,3), S=(12,34), R=(123,4), P=Q=x1 therefore fits: all tableaux are standard and the five partitions of4 form the chain 1111<211<22<31<4. The relevant interval 211<22<31 is saturated.

I read the completed proof `../../hecke-route/parabolic-pbw-obstruction.md` and the exact-certificate report `../../hecke-testing/counterexample.md`. The former proves that every nonzero e_T F e_R has PBW degree at least3, for arbitrary-degree F including all possible cancellations, whereas e_T x1 e_S x1 e_R has exact degree2 (symbol coefficient x1²(34)=1/256). It works with standard normalized row-column Young idempotents and either cross-relation sign. The latter gives a separate all-polynomial separating certificate for seminormal primitive idempotents at the same tableaux and dots; it does not rely on an invalid deduction that symmetric ideals vanish in the original algebra. Reverse-product certificates are reported by the testing agent but were not needed to make the row-column source reading legitimate.

The source does not specify which of these standard meanings of “Young idempotent” is intended. This is a genuine disclosure requirement, not an unfulfilled hypothesis: normalized row-column is a conventional reading, and the seminormal companion prevents the principal alternative from rescuing universal existence. Do not assert that the source explicitly defined the row-column formula. Arbitrary noncanonical choices of primitive idempotents are not covered merely by the word “Young”; no such extra universal claim is needed.

The author's own notes Definition8.1.1 p1 and 2026 paper p2 use s_i x_(i+1)-x_i s_i=1. The pure PBW proof is independent of the sign, and the computational certificate explicitly uses x_source=-z with s=permutation+divided-difference. Thus the result matches that convention.

The source's n=3 examples cannot determine the middle-hook convention: e_sign F_≤2(H3) e_triv=0. Indeed any nonzero element of that filtered corner would have a nonzero top symbol in e_sign(C[x]⋊S3)e_triv of degree≤2, requiring a nonzero alternating polynomial of degree≤2, impossible since the Vandermonde has degree3. Therefore all the displayed degree≤2 targets and collapsed sides are zero, whichever constant hook projector is inserted. This is a limitation of those examples, not an author error.

## Status and limits

The full live source and exhausted API discussion give zero answers and zero comments. The root's LTS response says unformalized/solution=null and exact-ID GitHub search found0. My prior bounded searches found no exact later sandwich-closure answer. These checks support candidacy but do not prove that no prior theorem or unpublished answer exists.

Fan Zhou's arXiv:2605.09261v1 (10 May2026), pp2–4, proves nil-Koszulity/BGG results for a particular quotient of a cyclotomic DAHA block via KLR/Soergel. His May2024 slides and October2025 rank1 note connect that project to the original motivation. This related later progress must be mentioned; it does not state the unrestricted polynomial-collapse assertion refuted here.

The full negative conclusion is precisely: **such a polynomial F does not always exist**, even for a tight chain and linear P,Q, under the declared conventional Young-projector definitions. It is not a classification of all solvable triples, a claim about rational/localized F, or a proof about the unidentified desired subalgebra's grading, quadraticity, or Koszulity. The accompanying finite module-membership method over the symmetric centre is a useful general computational answer, without promising quadratic relations.

The previously recorded source error in literal reduction modulo positive symmetric polynomials remains valid and independent. It is not needed by the obstruction.

No new search, Lean build, publication, repository edit, or commit was performed during this final scoped review.
