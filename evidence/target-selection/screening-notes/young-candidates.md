# Young/projector scout: no new unresolved target recommended

**Verdict:** exclude all six assigned candidates. MO90115 initially supplied a complete and source-faithful negative route, but an existing open PR already contains the same exceptional-S6 construction and the same pair of partitions. It is therefore not a genuinely new unresolved mathematical target. A catalogue `unformalized` label or unmerged formalization does not reverse that prior-work finding.

All work stayed in this temporary evidence directory. No publication, PDF, Lean workflow/build, repository edit, commit or new agent was performed.

## Original pages and current discussions

StackExchange API v2.3 `filter=withbody`, pagesize100, was read for the full six questions, all question answers, all question comments and every answer's comments. It returned:

| MO | Answers | Question comments | Disposition |
|---|---:|---:|---|
|242373|1|4|Already disproved by Grinberg's2016 answer; existing LTS solution/PR76421.|
|364633|0|0|Existing full rectangular trace statement120870, proof120878 and further PR174355; no novel route.|
|369601|0|8|Q1 explicitly acknowledged answered by the author via diagram-Specht literature; remaining property-X/history requests not fully resolved here. Existing PR170502 also needs scope scrutiny, not a novelty inference.|
|90115|0|3|The original actual-comparability obstruction is already contained in the mathematics of open batchPR176110.|
|204613|0|3|Existing statement124492/proof125032 gives the exact general scalar formula; classical trace argument independently checked.|
|471913|0|4|False character proportionality already refuted in the original2024 comments; existing PR156022 claims full image/rank formulas.|

The only answer across these six is MO242373 answer242498; the answers endpoint and its comments were exhausted. `questions.json`, `answers.json`, `question-comments.json`, `answer-comments.json` bind the raw API pages. No exact outer-automorphism objection occurs in MO90115's original page or its three current comments; this fact does not establish novelty because the existing pending PR is decisive.

Current LTS problem JSON was fetched with a normal browser User-Agent after bare urllib requests returned403. Files `status-mo-*.json` record the six responses. MO242373 lists disproofPR76421 as solution; MO364633 lists proofPR120878. The others report no solution, but all-state GitHub PR searches found substantive pending work. These catalogue states are not mathematical acceptance judgments.

## MO90115: exact original question and basis

The main question asks whether partitions represented in the centre of C[S_n] can be recognized as **comparable** from algebraic product/trace data alone. The edit asks for the corresponding partial order, motivated by common upper bounds and an analogue for general finite groups.

The initial phrase “a certain basis” is clarified in Adrien's comment231747: C_mu is the formal sum of all permutations of cycle type mu. The author replies in comment232022 that only the structural tensor and trace are known and the partition origins have been forgotten. Thus the conjugacy-class-sum basis is the preferred original reading. John Wiltshire-Gordon's remaining comment232291 mentions Kostka/dominance but does not change the source's explicitly defined **refinement** order.

For this reading, an intrinsic comparability relation must be invariant under every relabeling of the class-sum basis preserving product and canonical Frobenius trace. This is an information obstruction, not merely a preference for a natural formula: an automorphism leaves the input numerical structural tensor and trace unchanged but changes the proposed output relation.

## Complete checked S6 obstruction — excluded as prior work

Let alpha be the exceptional automorphism of S6 from its action on the six pentads (one-factorizations of K6). It sends a transposition of type(2,1,1,1,1) to type(2,2,2), and a3-cycle of type(3,1,1,1) to type(3,3).

A self-contained construction is bound in `check-s6-obstruction.py/.json`. There are15 synthemes (perfect matchings). Two disjoint synthemes have complement a triangular prism, whose3-edge-coloring is unique up to color permutation; hence they extend uniquely to a pentad. Each syntheme is disjoint from8 others, and each pentad containing it supplies4, so each lies in2 pentads. Counting gives6 pentads. Distinct pentads share at most one syntheme, and each syntheme identifies a unique pair of pentads. Fixing all pentads fixes all synthemes, hence all duads (each is an intersection of two synthemes), hence every point. Thus the action is faithful and gives an automorphism S6→S6.

The explicit six-pentad list in the JSON gives alpha(12)=(P1 P2)(P3 P4)(P5 P6), and alpha(123)=(P1 P4 P5)(P2 P6 P3). The code independently enumerated all720 images, checked injectivity, checked composition with all five adjacent transpositions for every element, and verified the class images. This is exact finite arithmetic, not a Lean verification claim.

Extend alpha C-linearly to C[S6]. It is an algebra automorphism, takes conjugacy classes bijectively to conjugacy classes, and fixes the identity coefficient. It therefore restricts to a based Frobenius-algebra automorphism of the centre, for the canonical coefficient-of-identity trace or its regular-trace scaling.

Yet (2,1,1,1,1) refines(3,1,1,1), by grouping2+1 into3. Its images(2,2,2) and(3,3) are incomparable in either direction: a sum of2-parts cannot be3, and a sum of3-parts cannot be2. Hence even **undirected comparability** is not recoverable from the unmarked based Frobenius centre. This answers the strongest main comparability question negatively; a separate dominance theorem would not suffice.

The pentad construction is classical. DeVos's *Group Actions*, Theorem8.8, PDFpp6–7, was read as prior background (`devos-group-actions.pdf/.txt`); no novelty is claimed for that theorem. The present finite incidence argument explicitly supplies injectivity and both required class images.

## Decisive prior-PR comparison

All-state searches were made for each exact `mo-ID`, including open and closed PRs. MO90115 has statementPR168415 and batchPR176110.

PR168415's description says “dominance order”; this description alone does not settle the source refinement/comparability problem. We did not infer resolution from it.

More importantly, batchPR176110 at head commit `980a73ba2a657fc466d1df10edc9d96230f6eb60` includes `statements/mo-90115.lean`, whose actual statement defines Refines by grouping multiset parts and asserts invariance of this **directed** relation under all product/trace-preserving class relabelings. The exact file was fetched/read and is cached as `90115-batch-statement.lean`.

A directed disproof alone could conceivably fail to answer undirected comparability: for example, the S4 class-algebra symmetry exchanging types(2,1,1) and(4) reverses refinement but leaves comparability unchanged because both are comparable with every partition of4. That possibility was explicitly checked rather than assuming the existing PR solved the full question.

However, the actual proof in batchPR176110 already uses **S6 and the exact same stronger pair**. The retrieved `proofs/mo-90115.lean` is cached as `90115-batch-proof.lean`. It defines pentads, constructs an involutive group automorphism, proves the two class images, preserves the structure constants and trace, and applies the result to gSwap and gCycle. Exact locators include `actionHom_involutive`, `outer`, `parts_swap`, `parts_cycle`, `parts_image_swap`, `parts_image_cycle`, `three_not_sum_of_twos`, and the final `OMA.disproof` specializing at6. It is not merely an S4 directed-orientation argument.

The file's registered endpoint negates directed Refines invariance, but its construction already exhibits a comparable pair taken to an incomparable pair. The reverse nonrefinement of(3,3) into(2,2,2) is immediate by3-divisibility; adding that line to a new formal statement would not be a new unresolved research resolution. The underlying full obstruction has already been found in this pending work.

The proof was obtained by the parent's exact-testing agent from that exact public commit after this scout's GitHub connector/raw/API reads hit429/502; I independently read its entire source and copied it here. No Lean recompilation or independent checker result is asserted. PR176110 is open/unmerged, with head repo `s66lem/open-math-agents`, branch `batch-lts-1`. Nonmerged status does not make the same mathematics novel.

## Marked transposition repair — sound support, not a new candidate

If T is additionally marked as the class sum of transpositions, define d_lambda=min{r : coefficient of K_lambda in T^r is positive}=n−number_of_parts(lambda). Then

lambda refines mu iff d_mu>=d_lambda and coefficient of K_mu in T^(d_mu−d_lambda) K_lambda is positive.

Every transposition changes cycle count by exactly1. A path of length number_of_parts(lambda)−number_of_parts(mu) must therefore consist entirely of cycle merges; conversely any grouping of the parts is realized by successive transpositions joining cycles. This proves both directions. Coefficients can themselves be obtained from product/trace, since tau(x K_mu)=|C_mu|·coefficient_(K_mu)(x) in S_n. Thus the repair uses only the original algebra/trace plus the distinguished T.

The owner's finite-parabolic marking makes this lost datum explicit: a subgroup of order2 is a Young parabolic exactly when its nonidentity element is a single transposition. The outer automorphism sends it to the cyclic order2 subgroup generated by a triple transposition, which is not a Young parabolic. The richer string/parabolic language therefore distinguishes data the unmarked centre forgets. This is useful structural support; no new generalized Mackey theorem is needed for the negative proof. The marked-transposition/cycle-merging connection is classical and is not being promoted as a fresh open problem.

## Prior work for the other candidates

MO364633's complete finite trace formula can be written as sum_M a_M² product_ij M_ij!, where a_M is the coefficient of X^M in per(X_p)^q. Indeed a_M counts column permutations in the corresponding row double coset, and the row-pair multiplicity is the parabolic intersection order product M_ij!. This independently checked full route is already the substance of merged statementPR120870 and proofPR120878; it also identifies a classical complex-Gaussian permanent moment. No new claim is made that its asymptotics or a simpler product are solved.

For MO204613, if c²=h c and cxc=a_x c with identity coefficient[c]_e=1, cyclicity of the identity-coefficient trace gives a_x=h·[xc]_e=h sum_g x(g)c(g^(-1)). This is the exact formula already proposed in PR124492 and proof125032. It is a routine consequence of the lemma supplied by the question, not new unresolved research.

MO369601's comments explicitly identify general diagram Specht modules, Ricky Ini Liu's thesis and restrictive diagram literature, and the author acknowledges Q1 answered. This scout has no complete source-verified answer to the surviving historical/property-X requests; it must not submit the already answered Q1 as the full question. The linked full thesis/historical literature was not exhaustively read in this rejection pass, and no contrary novelty claim is made.

MO471913's scalar-character claim is already refuted in its own comments; the standard central-block formula P(x)=sum_lambda Tr(rho_lambda(x))/dim(lambda)·e_lambda and left-ideal multiplicities rank(rho_lambda(x)) explain the distinction. ExistingPR156022 already addresses that full direction. MO242373 has an explicit posted counterexample answer and current LTS solution.

## Search and reading limits

Targeted exact-question/title, outer-S6/refinement/class-algebra, and later-work searches did not reveal an older exact MO90115 answer beyond the pending PR, but no worldwide novelty guarantee is asserted. That bounded absence is moot for selecting this target because the exact prior pending S6 proof was found. Some GitHub reads failed with429/502 and those error receipts are preserved; no unsupported claim of reading those inaccessible files is made. Other linked literature was not exhaustively audited after the candidates were excluded. See `source-errors.json` for the confirmed, narrowly scoped normalization/degenerate-case findings encountered in the consulted text.
