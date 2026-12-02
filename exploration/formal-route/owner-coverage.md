# Required owner-supplier coverage and connection advice

Read-only check, 2026-12-03. One materially applicable compiled supplier was found: the actual type-A symmetric-group Coxeter presentation in the fused-centrality owner project. No exact compiled owner supplier was found for degenerate affine Hecke PBW, the polynomial coinvariant quotient basis, generic divided differences/straightening, or polynomial Artin freeness over symmetric invariants. This note does not change the accepted20-item plan or claim a new proof/import check.

## Search scope and exclusions

Read root AGENTS.md/CLAUDE.md where present (only the Nge project had these among the eight listed roots). Searched relevant Lean source trees and registered state plans in:

| Owner repository | Relevant findings |
|---|---|
| artin-tits-normalisers-lean | Genuine abstract Coxeter/Artin groups, exchange/Matsumoto and parabolic geometry; no actual S_n presentation theorem in its retained source roots, and no requested polynomial/DAHA theorem. |
| fused-antisymmetrizer-centrality-lean | **Verified TypeACoxeterPresentationAndLength**, below. Finite Iwahori-Hecke standard-basis/PBW statements also occur; these are not DAHA PBW. |
| foulkes-parabolic-lean | Symmetric functions, alternants, Specht/Frobenius and induction modules. Registered root items alone are not proof credit; relevant subprojects have their own completed results. None is the polynomial coinvariant quotient/Artin-freeness theorem requested here. |
| kronecker-parabolic-lean | Verified VermaModulePbwModel is Lie/Verma/universal-enveloping PBW, not DAHA PBW. BGG support likewise does not supply DAHA straightening. |
| wreath-mixed-hom-lean | Wreath mixed-Hom presentation/compatibility; no exact requested supplier. Its retained compatibility workspace uses Lean4.33.1, but no candidate theorem needing that earlier evidence was found. |
| wreath-one-step-presentation-lean | Binary wreath coordinates and group presentations; no actual symmetric-group Coxeter or requested polynomial supplier. |
| nge-fock-span-counterexample-lean | Fock polynomial shifts, two-strand projectors and Gaussian parabolic sampling. These do not prove the present symmetric-ideal quotient basis, divided differences or invariant-ring freeness. |
| mackey-bimodule-diagrams-lean | Verified group-dot and Mackey/diagram results remain applicable to the regular-strand interpretation already recorded. Representation-theoretic coinvariants and cup-cap straightening are different from polynomial coinvariants and DAHA straightening. |

Searches excluded .lake and nested evidence/agent-work dumps. Exact import-source/artifact reads inside the pinned TauCeti dependency were made only after the registered fused owner supplier was identified, to inspect its actual dependency closure. No unrelated Euler project was searched. No English assertion or source-only snapshot was treated as a compiled supplier.

## Positive supplier: exact owner result and receipts

Owner repository `/home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean`, current inspected Git HEAD `80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f`.

- Source: `FusedCentrality/TypeACoxeterPresentationAndLength.lean`.
- Declaration: `TypeACoxeterPresentationAndLength`.
- Source SHA256: `671a88f70d82d6aaff964cfca0a7c0c8f38ab5acc2daf392f9c84ce2eefb7b19`, matching both state.proved and receipt.
- Actual artifact: `.lake/build/lib/lean/FusedCentrality/TypeACoxeterPresentationAndLength.olean`.
- Actual artifact SHA256: `5ec9da933b172f576db3b5f7656484da4175ae5f899ceb5ee48970594e331cfd`, matching receipt.
- Receipt: `evidence/TypeACoxeterPresentationAndLength-compile.json`, SHA256 `02eae686dde75730dd453538803d98a95943d0108fabcbff45f6f947cfe94639`.
- Receipt reports build exit0, axioms exit0, ok=true, and exactly `[propext, Classical.choice, Quot.sound]` for this theorem.
- Audit source: `evidence/TypeACoxeterPresentationAndLength-axioms.lean`, importing the exact module and printing that declaration's recursive axioms.
- Verified native workspace: Lean4.36.0-rc2, Mathlib `048fffa1dbcd080d3058fab41d8c188168595c22`, TauCeti `b2350004c40546f72a9ed4f47921b94b9517174e`.
- The separately retained 4.37.0-rc1 verification is also recorded in `evidence/workspace-verification/receipt.json`; the native4.36 evidence above already suffices for the earlier verified-result claim. The workspace receipt explicitly says native Step5 is deferred, so this note makes no owner Step5-completion claim.

The actual theorem, for each n>=2, supplies an equivalence

    phi : (CoxeterMatrix.A (n-1)).Group ≃* Equiv.Perm (Fin n)

which sends every canonical simple reflection to the ACTUAL adjacent swap, identifies length with inversion count, and characterizes reduced words. This is the mathematical Coxeter presentation supplier, not merely a generation theorem.

Its proof explicitly uses `TauCeti.permCoxeterSystem n`, `ps.mulEquiv.symm`, `ps.mulEquiv_symm_simple`, `TauCeti.permCoxeterSystem_simple` and the inversion-length theorem. The retained dependency defines this system for **every n**, including0 and1, using an exchange-condition proof. Thus the package has more uniform coverage than the owner's n>=2 wrapper.

## Minimum connection to the accepted native type

Read the actual accepted type from `state.json` at `translations.SymmetricGroupCoxeterPresentation`. It asks for an equivalence between S_n and `PresentedGroup rels`, where rels explicitly contains the words

    s_i^2,
    (s_i*s_j*s_i)*(s_j*s_i*s_j)^-1   when j=i+1,
    (s_i*s_j)*(s_j*s_i)^-1           when |i-j|>1.

This is not literally the type of the owner theorem, because Mathlib's CoxeterMatrix.Group uses relators `(s_i*s_j)^M_ij`. The minimum consumer connection is a local equivalence of these TWO presentations, followed by the existing owner equivalence. It must not be credited as closed merely by writing `exact TypeACoxeterPresentationAndLength`.

The connection requires only generic group identities: squares imply the diagonal Coxeter relation; the adjacent braid word and involutions imply the power3 relation and conversely; distant commutation and involutions imply power2 and conversely. The reversed adjacent orientation follows from the same relation. Build the two maps with `PresentedGroup.toGroup` / `CoxeterSystem.lift`, and prove inverse identities on generators with `PresentedGroup.ext` and `CoxeterSystem.ext_simple`. Match `TauCeti.BraidGroup.strand/strandSucc` to the exact native Fin constructors by extensionality of Fin and their value lemmas.

A source-level use of the wrapper begins:

    import FusedCentrality.TypeACoxeterPresentationAndLength
    obtain ⟨phi, hsimple, hlength, hreduced⟩ :=
      TypeACoxeterPresentationAndLength n hn

After the local relator equivalence `rEquiv`, the native map is `rEquiv.trans phi`. Handle n0/n1 by the empty generator presentation, or instead use the audited underlying all-n system `TauCeti.permCoxeterSystem n` for the same local connection. The latter avoids a genuine empty-size theorem gap, but still needs the word-relator connection. No proof is authored or compiled in this note.

These are the only mathematical connections needed for this supplier; redoing exchange, a cardinality bound, adjacent generation or the full Coxeter presentation would duplicate verified work. The current native accepted statement and plan remain unchanged.

## Import closure and compatibility boundary

**Do not claim current binary compatibility.** The consumer uses the same Lean4.36.0-rc2 but Mathlib `65d730f7150f21fdfa32f3e73a3f549c1f96a0e9`, whereas the verified owner artifact uses Mathlib048fffa. A successful old-workspace receipt is valid external verification, but does not establish that its .olean can be mixed into the current Mathlib cache. No import audit, port or rebuild was attempted.

Recursive source-import inspection, stopping at Mathlib/core library boundaries, found:

- Exact existing owner module closure: **94 non-Mathlib modules**:1 FusedCentrality,47 TauCeti,4 OwnerReuse,41 MackeyDiagrams and1 Supplementary. All94 source files and corresponding existing .olean files were present. There are105 distinct directly referenced upstream/core import module names across that closure; their own transitive cache belongs to the pinned old workspace.
- Minimal underlying `TauCeti.GroupTheory.Perm.Coxeter` closure: **16 TauCeti modules**, all with existing source and .olean, and41 distinct direct upstream/core imports. This is the realistic small source-staging option if the engine chooses a minimum consumer port instead of retaining the full existing wrapper artifact environment.

Minimal source root:

    /home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/.lake/packages/TauCeti/

Minimal artifact root:

    /home/lazyinspirit/Projects/fused-antisymmetrizer-centrality-lean/.lake/packages/TauCeti/.lake/build/lib/lean/

The16 exact module names are:

    TauCeti.Data.Fin.Basic
    TauCeti.Data.Finset.Inversions
    TauCeti.Data.Int.Cast.Basic
    TauCeti.Data.List.Rotate
    TauCeti.GroupTheory.Coxeter.Artin
    TauCeti.GroupTheory.Coxeter.Basic
    TauCeti.GroupTheory.Coxeter.Dihedral
    TauCeti.GroupTheory.Coxeter.ExchangeCondition
    TauCeti.GroupTheory.Coxeter.Length
    TauCeti.GroupTheory.Coxeter.Matrix
    TauCeti.GroupTheory.Coxeter.Parabolic
    TauCeti.GroupTheory.Coxeter.StrongExchange
    TauCeti.GroupTheory.Perm.Basic
    TauCeti.GroupTheory.Perm.Coxeter
    TauCeti.GroupTheory.Perm.Inversion
    TauCeti.GroupTheory.SpecificGroups.Braid.Basic

Key underlying bindings:

| Module | Source SHA256 | Existing .olean SHA256 |
|---|---|---|
| TauCeti.GroupTheory.Perm.Coxeter | `1d43b0c4e93c1921d165a8413a0aeb653ede9383525777093ac03bf13d40566d` | `d3b07e034342d6979cab2c9511f64de1e10a5d19dafba0047721ba2b6c23ce65` |
| TauCeti.GroupTheory.Coxeter.ExchangeCondition | `4dbe0a49d2a33ba8e3ada46a273e0e41096e5a45269a9f7f333d82aea1f7f357` | `790cd2f66b8f6f5cad5ce806deb2e2d9d99b7e135d8af0a04d2c7653f33c9b63` |
| TauCeti.GroupTheory.Coxeter.Length | `b11140134256eb3718561d2623d5754867f8825248eb63942a47456de9750080` | `8f97463031e4f35ba607a5f354d596cb17a4c1099577bda702112ff09e34f06b` |

The Artin-normalisers project already retains identical source plus built artifacts for five of those modules: Coxeter.Artin, Basic, Dihedral, Parabolic and StrongExchange. Its source tree lacks the other11; this is not proof that the complete16-module closure works at the current pin. In particular do not mix those five artifacts with the old TauCeti eleven solely on source equality.

If the native coordinator stages an exact archive, preserve module-relative paths, each source's SHA256, the .olean and every existing companion (`.olean.private`, `.olean.server`, .ilean, .ir/.ir.sig, trace/hash files), the relevant old manifests/toolchain, copyright headers, Apache LICENSE and provenance/receipt. The TauCeti modules use Lean's module-system private/server companions; archiving only their small public .olean discards relevant existing artifacts. For the exact wrapper, recursively collect all94 actual imported non-Mathlib modules from the three source roots: owner repository, owner `vendor/mackey-core`, and the pinned TauCeti package. Store each module's source/artifact hashes and its original root mapping; obtain the OLD pinned Mathlib cache once in a separate compatible workspace rather than overwriting the current cache. No archive was created here.

If a current-pin source port is necessary, a reasonable bounded scope estimate from read-only inspection is the16-module closure plus the small local relator/Fin-index bridge. It is not a guarantee of zero source repairs and does not justify rebuilding the entire94-module wrapper or TauCeti. The exact owner proof expression could be retained in a local wrapper with narrower imports after minimum compatible-source checking. That creates a new local consumer artifact whose hash/receipt must be recorded; the old receipt does not verify the edited imports or current-pin consumer. Parent/native coordinator must choose and run the minimum connection through the ordinary engine after existing calls settle.

## TauCeti provenance, license and trust scope

TauCeti is the external project `https://github.com/TauCetiProject/TauCeti`, not Mathlib and not an owner-created package. The inspected pinned README describes a human-directed/human-reviewed roadmap, AI-implemented mathematics and AI implementation review, and says the project is incubated by Lean FRO and the Mathlib Initiative. These are statements of the pinned project README, not an independent audit of every module or a claim that its content has Mathlib's human curation. The package and inspected source headers are Apache2.0, with attribution to The Tau Ceti contributors; preserve that license and attribution when vendoring.

For this task the important evidence is stronger and narrower than accepting an arbitrary unchecked dependency: the OWNER'S exact source theorem already compiled against the pinned TauCeti proof closure, and the retained recursive axiom receipt reports only the allowed standard three. Its actually used `permCoxeterSystem` and generator-identification proofs are in those proof dependencies. This supports using the exact verified owner result with disclosed provenance and minimum consumer compatibility checking. It does not grant blanket permission to treat every TauCeti source or English assertion as a supplier.

## Negative coverage conclusion

No exact source/compiled/Std3 supplier for the remaining requested endpoints was located in the eight owner source/registered-plan scopes. In particular, finite q-Hecke basisTw, Lie/Verma PBW, Fock polynomial shifts, symmetric-function Schur bases, module-induction coinvariants and diagram straightening are not interchangeable with DAHA PBW, the actual quotient by positive elementary symmetric polynomials, its divided-difference model, or polynomial freeness over the symmetric invariant subring. Native work on those existing items should continue. This bounded note makes no claim about all libraries outside the specified owner repositories.


## Completed current-cache dependency binding (2026-12-03)

This supplements the earlier pin-mismatch warning with a completed read-only artifact comparison. Root staged the exact16 TauCeti sources/artifacts and ran one bare import/recursive-axiom audit against the current consumer cache; that succeeded with Std3 for `TauCeti.permCoxeterSystem` and its simple-reflection theorem, without endpoint proof credit. The separate dependency binding below does not treat that import as fresh kernel revalidation.

The final comparison traversed **actual compiled `.ilean` directImports metadata recursively in both old and consumer workspaces**, including private/meta proof imports. It compared SHA256 of the public `.olean` and **every existing `.olean.private` companion**. Editor `.olean.server` companions were checked separately. This resolved the three cached modules lacking compiler setup records (`TauCeti.Data.Fin.Basic`, `TauCeti.Data.Int.Cast.Basic`, `TauCeti.GroupTheory.Perm.Basic`) from their actual compiled import metadata rather than leaving a source-only assumption. The initial13 setup records covered1437 upstream public artifacts; the recursive compiled-metadata pass extends that coverage.

Both old and current graphs have the SAME **1582 noncore modules and identical direct-import edges**:

| Prefix | Modules |
|---|---:|
| Mathlib |1278|
| Aesop |132|
| Batteries |74|
| ImportGraph |38|
| LeanSearchClient |4|
| Plausible |13|
| ProofWidgets |13|
| Qq |14|
| TauCeti |16|

Thus the checked upstream portion has1566 modules, including1278 Mathlib and288 other-package modules. All1582 public `.olean` files are byte-identical; all1582 private proof companions are byte-identical; all1582 editor server companions are also byte-identical. There are **zero changed, missing or ambiguous dependency artifacts**. Both graphs reach the same205 core-boundary modules at the same Lean4.36.0-rc2 toolchain paths, with identical public hashes. Core dependency traversal stops there because the toolchain is shared; no separate Lean/core rebuild or revalidation is claimed.

The complete module-by-module old/current artifact paths, SHA256 values, byte sizes, compiled import edges, setup-record provenance and core-boundary hashes are preserved in `upstream-public-olean-binding.json`. Its final SHA256 is `810744e9b3d573a12f80ef364c5ab37ece95bf9219d89fa1035f9335a9594ed1`.

Consequently the different repository-level Mathlib pins do **not** change any public or private artifact in this supplier's actual import closure. Together with the retained old compilation/Std3 receipt and root's current bare import/axiom audit, this provides exact cache-dependency binding for reuse of these16 existing artifacts in the consumer. A source port or upstream rebuild is not needed merely to repair a mismatch in this checked closure, because none was found.

This is still **not** a fresh kernel recheck of all imported proof terms, a proof of the native relator-word endpoint, or permission to count an arbitrary old artifact as compatible. The native coordinator still owns the local presentation/Fin-index connection to the unchanged accepted statement and its final controlled verification/axiom audit. No compilation, proof authoring, native credit, state/input edit, controller action or remote action occurred during this binding check.
