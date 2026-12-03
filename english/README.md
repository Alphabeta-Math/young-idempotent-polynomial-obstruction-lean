# English paper and exact certificates

The current manuscript is `young-idempotent-polynomial-obstruction.tex`; its compiled PDF has the same basename. Author: Ian Xiao. The current version includes the author’s requested AI usage disclaimer immediately after the abstract and a ticked Lean verification label. `../english-source-review/ai-credit-title-update.json` records the earlier title-credit revision’s hashes and confirms that restoring the original author/date block restores the verified mathematical manuscript exactly.

Build from the repository root with a standard TeX Live installation containing `amsmath`, `amsthm`, `mathtools`, `booktabs`, `microtype`, `tikz`, and `hyperref`:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=english english/young-idempotent-polynomial-obstruction.tex
```

The build receipt records the existing temporary package cache used on the managed machine. No system packages or Lean dependencies were installed for this paper.

The self-contained certificate verifier needs Python 3 and its standard library only:

```sh
python3 english/certificates/verify.py row-column
python3 english/certificates/verify.py seminormal
```

These commands reproduce the two four-row tables, all twenty zero selected rows in each case, the selected target entries, and the nonzero dual values `13/4` and `1/3`. They also check the defining Hecke/Coxeter relations and idempotency on the full 24-vector basis and the cyclic identities used for unrestricted polynomial spanning. Arithmetic is exact rational arithmetic. The resulting JSON receipts are beside the script. This is computational certificate evidence, not Lean evidence.

The mathematical scope is the full negative answer to universal polynomial collapse under the declared row-column convention, with a separate seminormal negative result. The paper retains every positive size, tight chain, standard tableau, and unrestricted polynomial degree in its positive statement. It does not claim to resolve the source's unspecified Koszulity program or a rational-localization classification.

Source snapshots, bounded reading limits, owner-language attribution, the main-result inventory, final compilation log, extracted text, and exact hashes are in `../english-source-review/`. Source question text is credited to Fan Zhou under CC BY-SA 4.0. The native workflow separately owns Lean proof planning, authoring, and verification.

The [disclaimer revision receipt](../publication/ai-usage-disclaimer/simple-status-revision.json) records the current source/PDF hashes and unchanged mathematical body. Earlier review and build hashes identify their historical snapshots.
