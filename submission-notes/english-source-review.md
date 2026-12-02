# Scoped English/source review

Reviewed TeX: english/young-idempotent-polynomial-obstruction.tex, SHA256 `5a23c0efba213ded0bb8249e0a942009592b227a17eea3a8c499df1bff24a63b`. Initial full draft read; corrected abstract, definitions, diagram, scalar-extension setup and source paragraphs reread at the bound hash. This review concerns source fidelity, abstract, quantifiers/conventions, later-work scope, and owner-theory attribution. Root separately reviews the complete mathematical proofs; no Lean or PDF acceptance is implied. No PDF was available for this scoped pass.

Verdict: ACCEPT for the stated source/scope review. The sole requested source-license correction is present in the bound version.

## Confirmed matches

- Abstract identifies Fan Zhou's MO469530 polynomial-collapse question, gives the actual n4 saturated chain and linear P=Q=x1, distinguishes normalized row-column and seminormal companion results, and does not claim Koszulity or rational-collapse results.
- Equation(4) is the closed mathematical all-size positive assertion: every n≥1, all partitions/tableaux with both actual dominance covers, every P,Q and some ordinary polynomial F of unrestricted degree in the actual complex Hecke algebra. The subsequent theorem gives its negation by a finite example; the statement has not been replaced by a selected matrix identity or degree-bounded surrogate.
- Definitions(1),(3) match the documented source cross sign and the separately declared standard row-column and seminormal constructions. The text expressly says the source did not select one formula. It does not misattribute the convention choice to Zhou.
- The source's n3 examples are correctly described as zero at degree≤2, so they do not identify the middle projector convention. This is not presented as an author error.
- The symmetric-ideal error is located and corrected: central coefficients are retained over the centre, or one applies a genuine representation. The finite argument claims only the implication from full-algebra equality to equality in a representation, not its converse.
- Later author work arxiv2605.09261v1 is described as a particular cyclotomic block followed by a quasihereditary quotient/KLR construction, with nil-Koszul/BGG results. The limits of the search and the unspecified original subalgebra are explicit.
- Owner attribution was checked against article-revision/mackey-bimodules.tex §1.2, Nodes and Linear dot labels, and §5 finite parabolics. For trivial lower group every supported group element is individually eligible; finite linear group labels on the regular group-algebra strand are legitimate. The manuscript explicitly introduces a new regular Hecke-algebra strand and open polynomial nodes, rather than falsely calling the original group-dot calculus a Hecke category. Its bottom-to-top right-multiplication convention and value-on1 inequality are consistent. It makes no claim that generalized Mackey is required or imported in Lean.

## Required correction completed

The initial bibliography entry `mo` credited Fan Zhou/date/URL but omitted source-text licensing. The bound version adds “Question text by Fan Zhou, licensed CC BY-SA4.0” with the license URL https://creativecommons.org/licenses/by-sa/4.0/. This preserves the original source attribution/license requested by the user and recorded in the live API `content_license`. It does not require changing the mathematical scope or distributing the new Lean code under that license; upstream Lean/code remains Apache2.0 under its NOTICE.

No text was edited by this reviewer. The saved snapshot english-reviewed-source.tex binds the exact reviewed source; later revisions need a scoped comparison before carrying this verdict forward.

The author confirmed the remaining edits since the initial full read are explicit complex scalar extension for the rational matrices, abstract attribution, reference spacing/formatting, and the independent certificate supplement. The reviewed complex model V=C[z]/(e1,e2,e3,e4) and rational operator/basis data correctly separate the source coefficient field from exact arithmetic. No additional source-scope change was identified.
