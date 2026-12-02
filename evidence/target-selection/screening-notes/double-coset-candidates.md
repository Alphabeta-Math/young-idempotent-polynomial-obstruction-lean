# Double-coset route: source/status exclusions

Result: no eligible new full-resolution target among the seven assigned MO questions or the subsequently prioritized MO90115. The exact questions, all currently returned answers and comments, and current LTS status responses are preserved here. All seven have zero posted answers; that count must not be confused with mathematical unresolvedness.

## Candidate decisions

| MO | Decision and evidence |
|---|---|
| 139522 | Already resolved in the author's own comment366265: “GAP was sufficient to solve this problem.” The requested practical double-coset computation is also identified as standard permutation-group computation by the preceding comments. |
| 340069 | Standard little-group/Clifford theory, explicitly resolved by the author in comment853259: Serre, Linear Representations of Finite Groups, section8.2. Other comments give Fell–Doran and Clifford-theory references. No claim to a new Mackey theorem. |
| 354728 | Current LTS status already records solution PR117212 (xor2k, 2026-12-01T21:07:51.523233+00:00). A concrete S4/V4 character example is also elementary and independently checked below. Excluded irrespective of the page's open category. |
| 414413 | Same author's later paper Colin D. Reid, “Multiple transitivity except for a system of imprimitivity”, arXiv2211.06848v3 (9Aug2024), explicitly studies exactly this condition. Lemma2.1 gives G=G(omega)gG(omega) disjoint-union G([omega]); put K=G(omega), H=G([omega]). Theorem1.3 classifies the finite block-faithful case, precisely the preferred core-free-H case. The original request for a name/literature is already answered: 2-by-block-transitivity. |
| 507683 | Literal existence question already has the normal-subgroup linear-growth answer in final comment1322425. Neither non-normality nor infinite index is required in the post. A stronger universal finitely-generated Hecke-pair linear bound is recorded below as an observation, not promoted to a newly unresolved original problem. |
| 162643 | A complete finite-quotient subcase argument is available below. The literal source says “Let G be a group”, not finite G, and no full arbitrary infinite-quotient argument or counterexample has been established here. Thus this is a partial result, not a full resolution. |
| 423042 | No full resolution established. The post asks both a universal reconstruction for the symmetric-group tower and a general analogue for arbitrary multiplicity-free towers. A possible obstruction under additional PBW/generation interpretations does not settle all requested data or the first question; it is not promoted. |
| 90115 | Exact prior PR176110 at commit980a73ba2a657fc466d1df10edc9d96230f6eb60 already contains the same S6 outer-automorphism obstruction, including the full original undirected comparability failure. See prior-90115-assessment.md/json. |

The Reid HTML source and its text extraction are saved as reid-2211.06848v3.html/.txt. I checked the introduction, exact Lemma2.1 equivalence/proof, and the scope of Theorem1.3; this report does not claim an independent audit of its entire classification.

## Source-versus-formal-target boundaries

The LTS main statement for MO162643 only formalizes the post's opening finite-simple-group impossibility remark. It does not ask HgK=KgH, the actual question. The LTS main statement for MO414413 only formalizes the opening standard characterization of 2-transitivity by two H-double cosets, omitting the actual K<H variation. Closing those statements would not resolve the respective full original questions. These are scope mismatches, not errors in the original mathematics.

Exact-ID GitHub searches scoped to lefttosolve2/open-math-agents returned no results for the seven original IDs. This is incomplete search evidence, not a no-prior-PR certificate: the LTS response for354728 itself records PR117212. For90115 the prior PR metadata and exact Git objects were positively retrieved. Status and searches are time-bound snapshots; later changes are possible.

## Scoped mathematical observation: MO162643 with finite G/core_G(K)

Write A=core_K(H) and B=core_G(K). Suppose G/B is finite, the two faithful permutation inclusions are isomorphic as in the question, and H<K<G has exactly one proper intermediate subgroup K. Then K/A is isomorphic to G/B.

If B is contained in H, normality of B in K implies B is contained in A, hence |K/A| <= |K/B| < |G/B|, contradiction. Thus B is not contained in H. Since B is normal in G, HB is a subgroup contained in K and strictly larger than H. Uniqueness of the intermediate subgroup forces HB=K. Since B is normal and contained in K, for every g, HgK=HB gK=KgK and KgH=KgBH=KgK. This proves the requested equality under the stated finite-quotient assumption, including finite G.

The finite cardinality comparison is essential to this argument. It is not valid for arbitrary infinite quotients. The linked earlier MSE720542 counterexample without homogeneity does not supply a counterexample with homogeneity; the author's comment explicitly distinguishes the added hypothesis. The linked MO160577 also does not impose blanket finiteness. No extension beyond the finite quotient is claimed.

## Scoped mathematical observation: linear bound for finitely generated Hecke pairs

Use the convention of the MO post: left cosets are r Lambda. Let S be a finite symmetric generating set of Gamma. For each s in S choose a finite set R_s of representatives for the left cosets in Lambda s Lambda; this is possible by the Hecke-pair condition. Let C=max{|r|: s in S, r in R_s}, enlarged if necessary to be nonnegative. Products of double cosets satisfy

(Lambda s1 Lambda)...(Lambda sn Lambda) = union_{r_i in R_si} r1...rn Lambda.

For completeness the induction uses left-Lambda invariance of the next whole double coset: (r Lambda)(Lambda s Lambda)=r(Lambda s Lambda)=union_{u in R_s}ru Lambda. Therefore each left coset contained in Lambda gamma Lambda, for |gamma|=n, has some representative of norm at most Cn. Every shortest representative sigma of that coset consequently has norm at most Cn, and d(gamma,sigma)<= (C+1)n. The same bound holds regardless of ties between shortest representatives. Thus the post's g(n) has a uniform linear upper bound for every finitely generated Hecke pair.

A concrete non-normal infinite-index example, if wanted, is Gamma=Z[1/2] semidirect Z, (x,m)(y,n)=(x+2^m y,m+n), Lambda=Z times{0}, generated by a=(1,0), t=(0,1). Conjugate Lambda by (x,m) to obtain 2^m Z times{0}; these are commensurable, Lambda is non-normal, its index is infinite and its core is trivial. For S={a,a^-1,t,t^-1}, representatives can be chosen R_a=R_a^-1={1}, R_t={t,at}, R_t^-1={t^-1}. Hence C<=2 and g(n)<=3n. Since Lambda contains a and |a^m| is unbounded with successive lengths differing by at most1, Lambda has elements at every integral distance n. Their double coset is Lambda, with shortest representative1, so g(n)>=n. Thus g is asymptotically linear. This proves a stronger observation but does not revive the literal already-comment-answered existence problem.

The ordinary Hecke coset-product rule is standard. A search located the same multiplication ingredient in Andrianov's Hecke-operator treatment (Mathnet English scan, formula1.1.1); I have not established that the above exact word-metric corollary is separately stated there. No novelty claim is made.

## Confirmed source issue, attributed precisely

MO354728 comment890447, rather than the original question, reverses the action convention. With the displayed definition D_g(k)=D(g^-1 k g), direct composition gives (D_g)_h=D_(hg). Thus g acting by D->D_g defines a left action, and the stabilizer of D_g is gHg^-1, as the original post states. The comment's proposed g^-1Hg is generally wrong.

Independent exact S4 example: take K=V4, and a nontrivial linear character chi with kernel{1,(12)(34)}. Its inertia group H has order8. At g=(123), the actual inertia subgroup is gHg^-1, distinct from g^-1Hg; h=(23) separates them. The saved Python checker verifies this by evaluating the character on all K and comparing inertia subgroups, not merely comparing a conjugation formula. It also checks w=(123), w'=(12)(123) are in the same H double coset but yield distinct character kernels, so inequivalent characters. This example confirms the requested elementary phenomenon, but the recorded existing solution excludes it as a new target.

MO423042's displayed Brauer relation (s_i^B)^2=s_i^B is also inconsistent with the ordinary Brauer permutation generator convention used in its neighboring relation: that generator is an involution, so its square is1. For example, the flip on C^2 tensor C^2 has square I and is not I, hence is not idempotent. This is a displayed convention/typographical issue, not a resolution of either universal-construction question.

## Reproducibility and limits

questions.json, question-comments.json, answers.json and answer-comments.json preserve all paginated API items returned for the seven original IDs: seven questions, zero answers and25 question comments. questions-and-comments.txt renders their complete contents. Linked-source files preserve the homogeneous-chain source and earlier MSE question/answer/comments. Current LTS API responses are status-mo-ID.json; searches and PR metadata are separately preserved. SHA256 hashes are in artifact-hashes.json.

Only the minimal finite S6 and S4 identities required for the prior-proof/source-comment checks were run. No Lean compilation, native audit, repository edit, publication, new agent, or commit was performed during this scout. No selected candidate has an honest new full-resolution claim from this route.
