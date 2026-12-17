# Two-batch recovery on a nonzero Pfaffian level

Mathematical Theory Genesis (MTG-007-D3). AI-generated mathematical discovery experiment initiated and coordinated by [Tae Coshida](https://orcid.org/0009-0005-8592-8389). **Status: experimental research artifact for public verification, not a formal scholarly publication or a claim of established priority.** The mathematical arguments and formal sources were produced by AI and are provided for inspection and reproducibility. Human peer review and academic novelty have not been established.

## Result

Let K be any field, d an even integer at least four, and N = d(d−1)/2. Consider an unknown labelled alternating matrix of order d over K whose Pfaffian is a prescribed nonzero value. In the two-batch deterministic entry-query model, the worst-case minimum total is N−1. If d ≥ 6, the first batch attains that total precisely when its graph has an isolated vertex and the other vertices form a clique with at most one edge missing. At order four the star is an additional successful first graph. The smallest first batch at this total contains N−d entries.

In the binary case, allowing bilinear directions in the second batch yields a construction with N−d−1 first queries and d second queries for even d ≥ 6. For d = 6 an independent exhaustive calculation establishes eight as the minimum first size in the mixed model with an entry-based first batch and a general linear second batch.

## Manuscript and evidence

- [Unreviewed technical note (PDF)](MTG_007_D3_Technical_Note_R6.pdf) and [LaTeX source](MTG_007_D3_Technical_Note_R6.tex)
- [Short theorem statement](MTG_007_D3_Expert_Brief_R6.md)
- [Complete entry-query theorem](D3/Main.lean), declaration `D3.exactTwoBatches`
- [Binary construction](Binary/Mixed.lean), declaration `MTG.Holes.strategy`
- [Reproduction instructions](REPRODUCE.md)

The 36 formal source modules are unchanged from the independently checked archive. The general entry-query theorem and the binary construction are fully formalized in their stated models. The whole negative direction of the mixed-query threshold is a paper proof with partial Lean formalization. Its order-six minimum is a finite computation. More general linear first-batch bounds are open in this manuscript.

## Reproduce

Install Python 3.11 or newer and Lean 4.37.0 (Std only).

```sh
python check_all.py
```

See REPRODUCE.md for separate proof roots, optional executable path and independent checking scripts. The package has a SHA-256 manifest. Prior literature is discussed in the manuscript. Corrections and literature pointers are welcome.

## Subsequent AI-assisted review (2026-12-17)

The project coordinator received separate review reports from Grok and Claude. Grok reported exhaustive order-four checks over F₅ across all 64 first-batch graphs, without recompiling Lean. Claude reported a clean Lean 4.37.0 build and independent finite checks at order four over F₂, F₃ and F₅, and at order six over F₂ (156 graph types; optimum 14 queries, no type attaining 13). These reports support the entry-query theorem within their tested scope; the actual test scripts, raw logs and immutable reviewed commit identifiers have not been supplied. They do not complete the negative mixed-model formalization, confirm priority, or constitute human peer review. The reviewers differed in their assessment of research significance.

## Attribution and publication status

Research coordination and project direction are attributed to Tae Coshida (ORCID 0009-0005-8592-8389). Generative AI contributed to mathematical exploration, proof construction, Lean source, computations, writing, and separate AI-assisted review. Human specialist review and confirmation of priority remain pending. Tae Coshida is credited for initiating and coordinating the experiment, not as a person who independently derived or verified the proofs. This material is not submitted to a journal or preprint archive; any such submission will be considered only after human specialist assessment. Corrections or counterexamples may be reported via GitHub Issues.

## Licensing

The formal and computational code is available under the MIT license (see LICENSE). The original technical note and documentation are available under CC BY 4.0 to the extent applicable rights exist (see LICENSE-NOTE.md). This is not a claim of exclusive rights over mathematical facts or AI-generated content.
