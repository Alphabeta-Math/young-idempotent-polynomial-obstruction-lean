# MO469530: original scope, convention, and later-work review

Review date: 2026-12-02. This is a source/status review, not a claimed complete new mathematical resolution.

## Original question and discussion

Primary source: https://mathoverflow.net/questions/469530 (Fan Zhou, 19 April 2024; edited the same day). Live StackExchange API retrieval returned the full question and **zero answers and zero comments**, with `has_more=false` for each endpoint. The question has no linked papers and gives no explicit formula for its Young idempotents.

Its precise concrete request is: for standard tableaux T,S,R of shapes λ<μ<ν forming a saturated length-two chain in dominance, and arbitrary polynomials P,Q in the commuting dots of the type-A degenerate affine Hecke algebra, find a **polynomial** F such that

    e_T P(x) e_S Q(x) e_R = e_T F(x) e_R.

The text then asks “What is the most I can say about something like this?” and welcomes general information on commuting dots past Young idempotents. The tail explains an intended subalgebra expected to have a grading, be generated in degree one, quadratic, and Koszul, but **does not specify that subalgebra**. A counterexample to existence of F answers the universal existence reading of the displayed question; it does not by itself prove/disprove the unspecified subalgebra's Koszulity or exhaust the broad algorithm request. A finite PBW/module-membership algorithm plus an explicit failed instance would be a substantial direct answer, provided its hypotheses and idempotents are disclosed.

The n=3 examples use T=column, S=(12,3), R=row, asserting

    e_T x1 e_S x1 e_R = -e_T x1*x2 e_R,
    e_T x1 e_S x2 e_R = e_T (x1^2+x1*x2) e_R,
    e_T x1 e_R = 0.

The source asks for polynomial F, not rational functions in a localization. A negative certificate after a central specialization rules out polynomial F in the original algebra. It need not rule out a rational expression whose denominator vanishes at the chosen central character.

## Idempotent and sign conventions

“One for each standard Young tableau” alone does not distinguish normalized row-column symmetrizers, reversed column-row symmetrizers, or Young seminormal primitive orthogonal idempotents. No question/comment/answer formula settles this. The row and column extremes agree for these conventions, but the hook middle idempotent does not. The author's examples are useful additional compatibility checks, not permission to silently choose a convention.

The author's own linked-from-homepage notes, `notes_degen_aff_hecke.pdf`, PDF p1, Definition 8.1.1, explicitly use

    s_i x_(i+1) - x_i s_i = 1,
    s_i x_i - x_(i+1) s_i = -1.

His 2026 Jacobi-Trudi paper, PDF p2, repeats “right minus left is straights” with exactly this sign. The basic commutation formula in the notes is

    s_i f = (s_i·f)s_i + (f-s_i·f)/(x_(i+1)-x_i).

Thus a computational model satisfying the opposite cross relation must transport dots by x_source=-x_model. For a product with two linear dots this leaves the target unchanged, and the span of all polynomial sandwiches is unchanged; nonetheless the transport should be stated explicitly.

## Later author work and literature

The author's current homepage, last updated 18 October 2026, was read, saved, and its paper links followed. It lists arXiv:2605.09261v1 (10 May 2026), *BGG resolutions, Koszulity, and stratifications, part II: the Jacobi-Trudi algebra*. Its introduction, PDF pp2–4, constructs a particular cyclotomic degenerate-affine-Hecke central block, identifies it with KLR, and then takes a further quasihereditary quotient. Theorems A/B prove nil-Koszulity and BGG resolutions for these Jacobi-Trudi algebras and relevant Soergel calculi. Its lower-half algebra and generators are then constructed in the KLR/Soergel setting (not a general Young-idempotent sandwich theorem in the unrestricted affine Hecke algebra). Its §10, p57, lists further questions. A full-document term/structure search found no “Young” or reference to MO469530. This is strong evidence of continuation/resolution of the **motivating project**, but does not establish that the displayed universal polynomial-closure assertion has been answered.

The author's May2024 slides, PDF pp126–130, logical slide35/39, describe the motivating future direction explicitly: a block of the degenerate affine Hecke algebra, stratification by Young idempotents, a Koszul lower-half analogue, and Jacobi-Trudi BGG. The author's 3 October 2025 five-page note *Categorifying Jacobi-Trudi: a phenomenon in rank1* says the phenomena were observed around the April2024 solar eclipse; its §1 uses only the two S2 projectors (1±s)/2 and a particular central quotient. It therefore does not fix the higher-rank tableau-idempotent convention or settle the unrestricted question.

Nearby older work located and screened:

* Alain Lascoux, arXiv:1011.5815 (2010), *Idempotents with polynomial coefficients*: quasi-idempotents in a group algebra with polynomial coefficients, assembled from Young matrix units/Vandermonde products. Its coefficient polynomials are central scalars in that algebra; it does not use the degenerate cross relation and is not an answer to the dot-sandwich problem.
* Eugene Stern, arXiv:2305.08301 (2023), *From Young's Lattice to Coinvariants*: seminormal matrix units, regular representations, coinvariant realizations; §2.2 introduces DAHA and the quotient to Jucys–Murphy elements, and §5 discusses future external DAHA actions. The screened sections do not assert the requested sandwich closure.

Bounded searches used the exact MO ID/title, exact phrases “multiply dots”/“Young idempotents”, the author plus Hecke/Koszul/Young, and sandwich/primitive-idempotent terminology. No exact later answer was found. This is **not a claim of worldwide novelty or a proof of unresolved status**. Root separately retrieved LTS HTTP200 `unformalized`, `solution=null`, and exact-ID GitHub search0; those are useful status observations, not sufficient novelty evidence.

## Confirmed source error: literal coinvariant reduction

The paragraph “Some further observations” says symmetric f is central, hence e_T f e_S=0, “so it suffices to consider P(x) in (polynomials) mod (positive degree symmetric polynomials).” The displayed vanishing for symmetric f is correct for different shapes; its inference to the entire ideal is false if understood as equality in the original affine Hecke algebra. For arbitrary g,

    e_T(fg)e_S = f(e_T g e_S),

and the latter need not vanish.

This fails **inside the question's actual n=3 tight chain**. Set T=column, S=(12,3), g=x1, f=x1+x2+x3. Compute the leading polynomial-degree coefficient of the identity permutation in PBW normal form of e_T x1 e_S. It is:

* normalized row-column: (x1-2*x2+x3)/18;
* normalized column-row: (x1-x2)/18;
* seminormal: (x1-x2)/12.

All are nonzero. Multiplication by the nonzero central polynomial f remains nonzero by PBW, although f*x1 belongs to the positive symmetric ideal. The exact rational leading-coefficient calculation is saved in `symmetric-ideal-leading-certificate.json`. A valid useful replacement is to use a finite basis **over** the symmetric polynomial centre, retaining central coefficients, or explicitly specialize the centre. This mistake does not preclude a counterexample found in a coinvariant representation: failure in any representation still disproves a universal polynomial equality.

## Additional bibliographic typo preserved

Lascoux arXiv:1011.5815v1, PDF p1, visibly prints the Vandermonde product with `1≤i≤j≤m`; diagonal factors then force zero for every nonempty list. The intended usual Vandermonde requires i<j. The page image `lascoux-page-1.png` was visually inspected. This is a local displayed-index typo, not evidence against the intended quasi-idempotent theorem and not offered as a new target.

## Verdict and remaining checks

There is no original public answer/comment to exclude MO469530 outright, and the specific polynomial-closure assertion was not located in the screened later work. The candidate remains **conditionally viable**, not confidently promoted: the parent/testing agents must still supply a complete checked obstruction or algorithm, verify the tight chain, exact source transport, and identify or cover the plausible idempotent conventions. No source formula currently justifies silently calling one convention the unique intended one. The 2026 author paper must be disclosed as related later progress, with the distinction between the unrestricted algebra and its special quotient.

No Lean build, repository edit, commit, publication, or message to the question author was performed.
