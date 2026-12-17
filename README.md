# Two-batch recovery on a nonzero Pfaffian level

Mathematical Theory Genesis (MTG-007-D3). AI-generated mathematical discovery experiment initiated and coordinated by [Tae Coshida](https://orcid.org/0009-0005-8592-8389). **Status: experimental research artifact for public verification, not a formal scholarly publication or a claim of established priority.** The mathematical arguments and formal sources were produced by AI and are provided for inspection and reproducibility. Human peer review and academic novelty have not been established.

## Result

Let K be any field, d an even integer at least four, and N = d(d−1)/2. Consider an unknown labelled alternating matrix of order d over K whose Pfaffian is a prescribed nonzero value. In the two-batch deterministic entry-query model, the worst-case minimum total is N−1. If d ≥ 6, the first batch attains that total precisely when its graph has an isolated vertex and the other vertices form a clique with at most one edge missing. At order four the star is an additional successful first graph. The smallest first batch at this total contains N−d entries.

In the binary case, allowing bilinear directions in the second batch yields a construction with N−d−1 first queries and d second queries for even d ≥ 6. For d = 6 an independent exhaustive calculation establishes eight as the minimum first size in the mixed model with an entry-based first batch and a general linear second batch.

## Manuscript and evidence

- [Unreviewed technical note (PDF)](MTG_007_D3_Technical_Note_R6.pdf) and [LaTeX source](MTG_007_D3_Technical_Note_R6.tex)
- [Short theorem statement](MTG_007_D3_Expert_Brief_R6.md)
- [Complete entry-query theorem](D3/Main.lean), declaration `D3.exactTwoBatches`
- [Binary construction on nondegenerate alternating forms](Binary/Mixed.lean), declaration `MTG.Holes.strategy`.
- [Pfaffian-one adapter and matrix-domain construction](Bridge/PfaffianBridge.lean), declarations `MTG.PfaffianBridge.nd_iff_pf_one`, `coordMat_fromMat`, `fromMat_coordMat`, `readEdges_matrix`, `fromMat_nd_iff` and `strategy_pfaffian`. [Fresh bridge build log](Bridge/build.log).
- [Reproduction instructions](REPRODUCE.md)

The original 36 Lean modules remain byte-identical to the checked archive. One new cross-development module now proves the binary model adapter, which the original technical note explicitly left unformalized. It uses the very same signed recursive `D3.pf` definition, the two-element field, and the existing binary `Alt.nd` (trivial radical). In every even dimension, an alternating form is nondegenerate exactly when the Pfaffian of its coordinate matrix is one. The coordinate-matrix conversion and its inverse are proved in both directions, including agreement of entry queries. The new matrix-domain theorem establishes the binary upper construction with the exact query counts for every even d ≥ 6, by composing the adapter with the original recovery proof. A clean Lean 4.37.0 build and standard-axiom audits are recorded in the bridge log. This closes the positive construction's representation gap, **not** the whole negative direction of the mixed-query threshold, which remains a paper proof with partial Lean formalization. Its order-six minimum is a finite computation. More general linear first-batch bounds remain open. The original R6 PDF/TeX is preserved as a historical version; its statement that no formal adapter had been supplied is superseded by this addition.

## Reproduce

Install Python 3.11 or newer and Lean 4.37.0 (Std only).

```sh
python check_all.py
```

The adapter can also be rebuilt alone with `python Bridge/verify.py /path/to/lean` (it rebuilds all of its original dependencies in a fresh temporary root). See REPRODUCE.md for the original separate proof roots, optional executable path and independent checking scripts. The package has a SHA-256 manifest. Prior literature is discussed in the manuscript. Corrections and literature pointers are welcome.

## Subsequent AI-assisted review (2026-12-17)

The project coordinator received separate review reports from Grok and Claude. Grok reported exhaustive order-four checks over F₅ across all 64 first-batch graphs, without recompiling Lean. Claude reported a clean Lean 4.37.0 build and independent finite checks at order four over F₂, F₃ and F₅, and at order six over F₂ (156 graph types; optimum 14 queries, no type attaining 13). These reports support the entry-query theorem within their tested scope; the actual test scripts, raw logs and immutable reviewed commit identifiers have not been supplied. They do not complete the negative mixed-model formalization, confirm priority, or constitute human peer review. The reviewers differed in their assessment of research significance.

A subsequent user-supplied Muse review reported a clean rebuild of the original proof modules, exhaustive order-six checks over all 32,768 labeled first-batch graphs, and an independent reproduction of the finite mixed-model order-six minimum. It specifically noted the missing formal implication between the binary nondegenerate-form model and the Pfaffian-one promise. This correction was addressed by the new adapter above and tested by the project in the recorded fresh build; Muse's original reports themselves are not accompanied by archived raw logs, scripts or exact reviewed SHAs. The prior-art and significance assessments remain tentative; no human peer review or established priority is claimed.

## Attribution and publication status

Research coordination and project direction are attributed to Tae Coshida (ORCID 0009-0005-8592-8389). Generative AI contributed to mathematical exploration, proof construction, Lean source, computations, writing, and separate AI-assisted review. Human specialist review and confirmation of priority remain pending. Tae Coshida is credited for initiating and coordinating the experiment, not as a person who independently derived or verified the proofs. This material is not submitted to a journal or preprint archive; any such submission will be considered only after human specialist assessment. Corrections or counterexamples may be reported via GitHub Issues.

## Licensing

The formal and computational code is available under the MIT license (see LICENSE). The original technical note and documentation are available under CC BY 4.0 to the extent applicable rights exist (see LICENSE-NOTE.md). This is not a claim of exclusive rights over mathematical facts or AI-generated content.
