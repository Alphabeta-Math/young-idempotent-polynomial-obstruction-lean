# Statement source-fidelity table

The official target is `OMA.S_mo_469530.Crc`, closed by the sole `theorem main`. It is the native all-size positive normalized-row-column assertion, separated from the native endpoint's additional n4 witness. The statement file has no ambient variables, custom imports, theorem suppliers, or representation parameters. Native source/state and frozen English artifacts are untouched.

| Original source requirement | Public Lean implementation | Fidelity / convention |
|---|---|---|
| Type-A degenerate affine Hecke algebra over C | `Generators`, `Free`, `relators`, `ideal`, `H`, `quotientMap` | Actual quotient of the complex free algebra by the two-sided ideal of all seven relation families; not matrices or a chosen representation. |
| Commuting dots and symmetric group generators | First four relator families plus `x`,`s`,`adjacent` | Dot commutation, involutions, adjacent braid, and distant reflection commutation. Fin zero-based indices represent source labels minus1. |
| Source cross sign | Last three relator families | Distant dot commute; s_i*x_hi - x_lo*s_i =1; x_hi*s_i - s_i*x_lo =1, equivalent to the second usual cross relation. |
| Canonical polynomial and permutation evaluation | `onGenerators`; existential `perm`,`dot` within every size | Maps into this exact H_n, fixed on adjacent swaps and polynomial variables. They are unique, since those generate. This is the native formulation; it neither quantifies over arbitrary algebra models nor permits changed projector families. |
| Every size | `∀ n : Nat, 0 < n → ...` | All positive sizes; no n4 restriction in the statement. |
| All partitions and standard tableaux | `Shape`,`Cell`,`Tableau`,`IsStandard`,`Std` | Genuine Young diagrams of card n, bijective cell labels, strict adjacent row/column increase. |
| Tight dominance chain | `precedes`,`strict`,`cover` | Native bounded prefix test includes all nonconstant prefixes. Row lengths are zero beyond the shape. Both covers quantify absence of every intermediate partition of n. |
| Young idempotent | `rowColumn` | Explicit normalized row symmetrizer times signed column antisymmetrizer; the source did not specify a formula. Hook product is the native cell formula. |
| Ordinary polynomial P,Q,F | `Pol n := MvPolynomial (Fin n) Complex` | ∀P Q, ∃F with no degree bound, localization, or central specialization. |
| Displayed sandwich equality | Last clause of `Crc` | Same factor order in the actual algebra. |
| Seminormal convention | Header disclosure; not conjoined in main | Separate companion reading/result, preserving distinct source interpretations. |
| Motivating unspecified subalgebra / Koszulity | Explicitly outside this target | No universal Koszul/rational conclusion is invented. |

## Source and credit

Fan Zhou, MathOverflow469530,19April2024, https://mathoverflow.net/questions/469530. Full source, empty answer/comment lists, and documented author's sign convention are already archived in evidence/target-selection/source-review/. Source text CC BY-SA4.0; public Lean contribution follows LeftToSolve Apache2.0. The statement header retains both the original author/source and the convention limits. The literal symmetric-ideal inference is recorded in docs/literature-errors.md but is not used to define or refute the target.

## Definition connection

`NativeStatementConnection.lean` contains a separate submission-only check: the public definitions followed by the exact native Crc let-block extracted from Proofs/FailureForNormalizedRowColumnIdempotents.lean, and an equality proved by `rfl`. It imports the existing verified native endpoint but does not modify or rebuild native source/state. The connection compiled successfully with the equality proved by `rfl`; exact inputs and output are bound in native-statement-connection.json. A connection-only noncomputable section avoids executable-code specialization from the imported TauCeti source; the public statement is unchanged. This connection is not new registered proof credit.
