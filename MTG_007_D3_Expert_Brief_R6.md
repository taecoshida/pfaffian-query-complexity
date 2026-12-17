# Two-batch recovery on a nonzero Pfaffian level

Public experimental theorem note for specialist review, 17 December 2026. AI-generated discovery experiment, coordinated by Tae Coshida, MTG-007-D3. Novelty and human peer review are pending.

**Question for the reader.** Is the precise two-batch classification below already known, or derivable as a standard consequence of a published theorem on alternating matrices, graph matchings or query complexity?

## Model and main result

Fix a field K, an even order d ≥ 4, and a nonzero t ∈ K. An unknown labelled alternating matrix A has Pf(A) = t. An entry query reveals one off-diagonal entry in a fixed basis. There are exactly two opportunities to issue batches of queries, and the second batch is chosen only after observing all answers to the first. A correct strategy identifies every possible A without error. Let N = d(d−1)/2.

We obtain a worst-case minimum total of **N−1 entry queries**. For d ≥ 6, a first-batch graph H admits a strategy with worst-case total at most N−1 **if and only if** H has an isolated vertex and the other d−1 vertices induce a clique with at most one edge deleted. In order four, K₁,₃ is an additional possibility. Thus at the optimal total, the minimum first-batch size is N−d.

## Why the restriction matters

At a fixed first response, an entry may be omitted in a strategy spending at most N−1 queries only if its Pfaffian cofactor is nonzero at every feasible completion of that response. If the cofactor vanishes at one feasible matrix, changing only that entry yields a distinct feasible matrix with identical answers. Conversely, a shared nonzero cofactor allows recovery from the remaining entries. The proof combines this criterion with witnesses and deletion of the endpoints of an observed edge, including exhaustive logical base cases in orders four and six and an induction to all higher even orders.

Over F₂, suppose the first batch still comprises entry queries, but the second batch may use bilinear measurements uᵀAv. For every even d ≥ 6 a first graph omitting a star and two disjoint internal edges gives total N−1 with initial size N−d−1. The order-six minimum of eight first queries in this mixed model is additionally established by exhaustive computation. The first-batch minimum for arbitrary directions is left open. The paper also states sharp thresholds for a star plus internal matching pattern with linear second queries, distinguishing F₂ from larger fields.

## Verification and scope

The complete entry-query theorem is machine-checked in Lean 4.37.0 (Std) as `D3.exactTwoBatches`. The binary construction is separately checked in the equivalent normalized quadratic translation-family model as `MTG.Holes.strategy`. Both clean builds, 36 source modules in total, were reproduced under separate AI-assisted review. The negative part of the mixed-query threshold has a paper proof and partial formalization; the order-six mixed minimum is a finite computation. No claim of human review or established priority is made.

Related works considered include R. Meshulam, [Maximal rank in matrix spaces via graph matchings](https://arxiv.org/abs/1703.05551), C. de Seguins Pazzis, [On affine spaces of alternating matrices with constant rank](https://arxiv.org/abs/2307.10347), and Mande, Sanyal and Zamaraev, [Complexity of learning matchings and half graphs via edge queries](https://arxiv.org/abs/2507.03151). No directly equivalent result was found in the accessible literature examined.

The full unreviewed technical note, formal source files, verification scripts and independent review evidence are available in this repository. A reference to an equivalent or closely related result would be especially valuable. A short indication of an appropriate specialist or venue would also be welcome.
