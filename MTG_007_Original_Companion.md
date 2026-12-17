# Exact fixed and adaptive triple-sign reconstruction of normalized quadratic translation families

**Companion research note — MTG-007 (original theorem), linked to MTG-007-D3.**
AI-assisted mathematical exploration coordinated by Tae Coshida (ORCID 0009-0005-8592-8389). This is an unreviewed explanatory note about an existing experimental research artifact, not a formal scholarly publication, a claim of priority, or a separate new discovery. Version R2, 2026-12-18.

## Abstract

For even dimension \(d\ge 4\), consider the translation family of a normalized quadratic Boolean function with nondegenerate polar form on a labelled binary vector space. The entire table of erasure-robust separation outcomes is independent of the unknown family. Nevertheless, triple correlations have nonzero mass and their signs determine the family. We give self-contained proofs that the exact deterministic worst-case numbers of sign queries are \(\binom d2\) for fixed queries and \(\binom d2-1\) for adaptive queries, the latter obtainable in two batches. The proofs use classical linear algebra and a kernel-avoidance argument. We identify the publicly accessible formal source for the core and distinguish it from supplementary internal verification. A separate Pfaffian reconstruction result (MTG-007-D3) studies the structure of optimal first-round entry-query graphs.

## 1. Observation model

Let \(V=\mathbb F_2^d\) with fixed coordinate labels, \(d=2m\ge4\), and write \(N=\binom d2\). Let \(f:V\to\mathbb F_2\) have polar form

\[
A_f(u,v)=f(u+v)+f(u)+f(v)+f(0).
\]

Assume \(A_f\) is bilinear, alternating and nondegenerate. Set \(g(x)=(-1)^{f(x)}\) and require \(M(f)=\sum_x g(x)>0\). The object to recover is the **unordered set of rows** \(R_f=\{x\mapsto f(x+s):s\in V\}\), with column labels preserved. Coordinate changes are not quotiented out.

The free success table \(T_f(S,k)\), for every \(S\subseteq V\) and integer \(k\ge0\), records whether the restrictions of any two distinct rows remain distinct after deleting any at most \(k\) positions from \(S\).

A paid query names three distinct points \(p,q,r\in V\) and returns the sign bit of

\[
C_f(p,q,r)=\sum_{s\in V}g(s+p)g(s+q)g(s+r).
\]

No individual row is supplied. Fixed queries must be chosen before any sign answers. Adaptive queries may depend on earlier bits. The cost is the maximum number of sign bits, without error, over all admissible families. Counting work, physical observation costs and noise are outside this model.

**Theorem.** For every even \(d\ge4\), the free success table is identical for all admissible candidates. The candidates are identifiable using triple signs, and for every nonnegative integer budget \(b\), a universally correct deterministic fixed (respectively adaptive) strategy exists if and only if \(b\ge N\) (respectively \(b\ge N-1\)). The adaptive optimum is attained in two nonempty batches.

## 2. Family parametrization and the free table

For \(u\ne0\), the derivative \(f(x)+f(x+u)\) is a nonconstant affine function of \(x\); its linear part is \(A_f(u,x)\). Thus \(\sum_x g(x)g(x+u)=0\). At \(u=0\) the sum is \(2^d\). Summing over all \(u\) gives \(M(f)^2=2^d\), hence normalization fixes \(M(f)=2^m\).

Each nonsingular alternating matrix \(A\) is realized by the quadratic \(\sum_{i<j}A_{ij}x_ix_j\) with its constant adjusted if necessary to obtain positive mass. Two functions with the same polar form differ by an affine function: subtracting them yields zero polar form, hence after subtracting the value at zero the difference is additive. Nondegeneracy means each linear functional is \(A(u,\cdot)\) for a unique \(u\), so a translation absorbs the linear difference. The remaining constant must vanish by positive mass. Conversely, translation preserves the polar form. Therefore

\[
R_f=R_h\quad\Longleftrightarrow\quad A_f=A_h.
\]

For distinct shifts \(s,s+u\), the row difference is
\(A_f(u,x)+f(s)+f(s+u)\).
As \(s\) varies both constant values occur. As nonzero \(u\) varies all nonzero linear functionals occur. Therefore the supports of the differences of pairs of rows are precisely the affine hyperplanes of the labelled vector space. Consequently

\[
T_f(S,k)=1\quad\Longleftrightarrow\quad
\min_{H\text{ affine hyperplane}}|S\cap H|>k.
\]

This independent-of-\(A_f\) table carries no identifying information in the promise class.

## 3. The triple sign is a linear measurement

Writing \(a=q+p\), \(b=r+p\), the quadratic identity

\[
g(x)g(x+a)g(x+b)=(-1)^{A_f(a,b)}g(x+a+b)
\]

gives \(C_f(p,q,r)=2^m(-1)^{A_f(a,b)}\). Thus the answer bit is \(A_f(a,b)\). This is a linear functional of the \(N\) matrix entries above the diagonal. All basis-pair evaluations are allowed: use triples \((0,e_i,e_j)\) for \(i<j\). These recover \(A_f\) and hence \(R_f\), giving the fixed upper bound.

The three-distinct-points requirement is equivalent to \(a,b\) being nonzero and distinct. Over \(\mathbb F_2\) a nonzero vector pair with distinct elements is independent. Repeated points, if permitted, supply only constant sign bits.

## 4. Fixed lower bound: a difference-set argument

Let \(\mathcal S\) be the nonsingular alternating matrices on \(V\). We show \(\mathcal S+\mathcal S=\mathrm{Alt}(V)\). The classical fact used here is that an alternating form of rank \(2t\) splits into \(t\) hyperbolic pairs and a radical. This follows inductively by choosing a pair with value 1 and taking its orthogonal complement. In a reordered basis an arbitrary alternating matrix is therefore

\[
J(P)=\begin{pmatrix}0&P\\P^T&0\end{pmatrix},
\qquad P=\operatorname{diag}(I_t,0_{m-t}).
\]

There exist invertible \(m\times m\) matrices \(U,U+P\). Here is a direct construction.

- If \(t<m\), take \(U\) to be a cyclic permutation matrix. The equation \((U+P)x=0\) means that the coordinates along the cycle satisfy successive equalities of the form \(x_{i+1}=p_i x_i\), after choosing the cycle orientation; because at least one \(p_i=0\), all coordinates vanish.
- If \(t=m\), take \(U\) to be the companion matrix of the monic polynomial \(X^m+X+1\). Its constant coefficient and its value at 1 are both 1, since \(m\ge2\). Thus both \(U\) and \(U+I\) have trivial kernels.

Both \(J(U)\) and \(J(U+P)\) are nonsingular alternating matrices and their sum is \(J(P)\). Congruence back to the original basis establishes the claimed sumset. This construction is also a special case of the classical two-invertible-summand theorem of Zelinsky.

Now fewer than \(N\) fixed queries define a linear map on the \(N\)-dimensional vector space of alternating matrices with nonzero kernel. Choose a nonzero kernel element \(D\), write it as \(X+Y\) with \(X,Y\in\mathcal S\), and note that \(X\ne Y\). They give the same transcript, including the same free table. A decoder cannot recover both. This proves optimality even against the larger class of arbitrary fixed linear measurements.

## 5. Adaptive lower bound without an enumeration formula

For a uniformly random alternating matrix \(A\), let \(Z(A)\) count its nonzero kernel vectors. For each fixed nonzero vector \(v\), change basis so that \(v\) is first. The event \(Av=0\), interpreted as zero pairing with every vector, imposes exactly \(d-1\) independent linear conditions. Thus

\[
\mathbb E Z=(2^d-1)2^{-(d-1)}=2-2^{1-d}.
\]

Every alternating matrix has even rank. Since \(d\) is even, a singular matrix has kernel dimension at least 2, and hence \(Z\ge3\). It follows that the nonsingular fraction is at least \((1+2^{1-d})/3>1/4\). Consequently \(|\mathcal S|>2^{N-2}\).

A binary decision tree of worst-case depth at most \(N-2\) has at most \(2^{N-2}\) leaves, which cannot distinguish these candidates. This argument permits arbitrary adaptive linear queries, indeed arbitrary binary answers capable of distinguishing the candidates. The free table cannot change the count.

For comparison, the classical count is \(|\mathcal S|=2^N\prod_{j=1}^m(1-2^{-(2j-1)})\), obtainable from the orbit size of the general linear group acting on nondegenerate alternating forms. The lower bound also follows immediately from that count.

## 6. Optimal two-batch reconstruction

Write \(A=\left(\begin{smallmatrix}C&b\\ b^T&0\end{smallmatrix}\right)\) with \(C\) alternating of odd order \(d-1\).

1. In the first batch query every entry above the diagonal of \(C\), using basis triples. This costs \(\binom{d-1}2=N-(d-1)\).
2. The radical of \(C\) is nontrivial by even rank. For any nonzero \(r\in\ker C\), nonsingularity of \(A\) implies \(b^T r=1\), since otherwise \((r,0)\in\ker A\). The radical must be one-dimensional: a linear functional cannot be nonzero on every nonzero vector of a space of dimension at least 2.
3. Choose the smallest \(j\) for which \(r_j=1\); query simultaneously every \(b_i\) except \(b_j\), costing \(d-2\); recover \(b_j=1+\sum_{i\ne j}b_i r_i\).

Both batches are nonempty for \(d\ge4\), and the total is \(N-1\). The second batch depends only on the full first transcript. Transcripts inconsistent with any admissible input can be assigned any legal second batch and decoder output, so the existence claim is a total deterministic strategy. The fixed lower bound rules out one-batch attainment of this smaller number.

Equivalently, \(\det A=\operatorname{Pf}(A)^2\) implies \(\operatorname{Pf}(A)=1\) over \(\mathbb F_2\). Expanding along the last row gives \(1=\sum_i b_i\operatorname{Pf}(C_{\widehat i})\). These coefficients are known after the first batch, and one of them is 1. This is the Pfaffian counterpart of the radical argument and explains the relation to structured entry-query recovery.

## 7. Scope and relation to existing mathematics

At \(d=2\) the promise class has one candidate, so both optimal costs are zero; the fixed formula intentionally excludes that dimension. Odd-dimensional nonsingular alternating forms do not exist. If coordinate labels were quotiented out up to congruence, the class would also have one candidate. Degenerate or non-normalized quadratic functions require separate observations and results.

The geometric triple predicate is the classical symplectic two-graph predicate, up to the sign convention [1]. Full triple correlation uniqueness is covered by a general Fourier theorem [3], since the quadratic bent signs have no zero Walsh coefficients. The free-table result uses the classical affine geometry of row differences [2]. The fixed bound is a short consequence of the classical summand theorem [4] and the general linear identification criterion [5,6]; the adaptive bound is a counting consequence [7] and a row-completion argument, also immediate using the classical Pfaffian row expansion [8].

The literature review also covers randomized property testing of quadratic bent functions [9] and rank testing with matrix-entry queries [10]. These ask whether an input belongs to a class or is far from it, whereas this note assumes the promise and recovers the entire labelled translation family exactly. The results are not comparisons of identical query models.

Our literature review has not located a prior source stating the two exact optima together in this labelled quadratic-family observation model. Such an absence from the sources reviewed does not establish priority. The contribution of this companion note is a self-contained explanation of the exact optimization problem, the joined result, and its relation to existing machine-checked core sources; none of the classical ingredients is claimed as new. The fixed and adaptive bounds also follow from standard ingredients in the specified model.

## 8. Companion relation to MTG-007-D3 and reproducibility

The original theorem permits arbitrary legal triple queries. The coordinate triples suffice for both upper bounds. MTG-007-D3 instead concerns the graph structure of coordinates queried in the first of two entry-query rounds under a specified nonzero Pfaffian. Its classification is a separate statement; the row-exclusion scheme in Section 6 provides the elementary bridge. The original theorem supplies the binary global budget, while the graph classification gives structural information that the numerical optimum alone does not imply. No classification of general bilinear measurement batches follows from this note.

The existing D3 repository is [pfaffian-query-complexity, archived commit 4bde8f6](https://github.com/taecoshida/pfaffian-query-complexity/tree/4bde8f657ec9b66b0547dc5ac81e6c92b325b374). The original core already appears in the public [Binary/Genesis.lean at commit 23fe15e](https://github.com/taecoshida/pfaffian-query-complexity/blob/23fe15e7727e11feeb923d017ea5a89ad4c1ab30/Binary/Genesis.lean). This draft is a companion explanation and supplementation, not an assertion of a new discovery separate from that existing disclosure.

For the publicly reproducible core, readers may inspect [Binary/Genesis.lean at pinned commit 4bde8f6](https://github.com/taecoshida/pfaffian-query-complexity/blob/4bde8f657ec9b66b0547dc5ac81e6c92b325b374/Binary/Genesis.lean), in particular `fixedMin`, `fixedAttained`, `adaptiveMin`, `adaptiveAttained`, and `invisible`, and the repository's [reproduction instructions](https://github.com/taecoshida/pfaffian-query-complexity/blob/4bde8f657ec9b66b0547dc5ac81e6c92b325b374/REPRODUCE.md). These public declarations are not asserted to encode every detail of this note without an additional semantic bridge. An earlier internal supplementary audit reports a Lean 4.37.0/Std clean build of `MTG.Audit.original007` with the standard axiom dependencies only. That supplementary source archive is not included in this note; this version does not claim a new Lean execution or independent public reproduction of those supplemental declarations. In particular no external original-specific human endorsement is asserted.

## References

1. J. J. Seidel (1973), [On two-graphs](https://pure.tue.nl/ws/portalfiles/portal/2088237/252851.pdf), Def. 3.1.
2. W. M. Kantor (1975), [Symplectic groups, symmetric designs, and line ovals](https://darkwing.uoregon.edu/~kantor/PAPERS/symplsymdes.pdf), Thm. 3(ii).
3. R. Kakarala (2012), [The bispectrum as a source of phase-sensitive invariants for Fourier descriptors: a group-theoretic approach](https://arxiv.org/abs/0902.0196), Thm. 2.
4. D. Zelinsky (1954), Every Linear Transformation is a Sum of Nonsingular Ones, Proc. AMS 5, 627–630, [doi:10.1090/S0002-9939-1954-0062728-7](https://doi.org/10.1090/S0002-9939-1954-0062728-7). Original text unavailable in this review; Section 4 has an independent direct proof, and the bibliographic record and later literature corroborate the stated general result.
5. A. V. Chashkin (2014), [On linear operators injective on arbitrary subsets](https://www.mathnet.ru/eng/uzku1273), Uchenye Zapiski Kazanskogo Universiteta, 156(3), 132–141.
6. E. Abbe, N. Alon, A. S. Bandeira, C. Sandon, [Linear Boolean classification, coding and “the critical problem”](https://web.math.princeton.edu/~nalon/PDFS/annulus7.pdf), introduction.
7. A. Pott, K.-U. Schmidt, Y. Zhou, [Pairs of quadratic forms over finite fields](https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Diskrete_Mathematik/Publications-schmidt/quad_pairs.pdf), Thm. 1, Sections 2–3.
8. S. Okada (2019), [Pfaffian Formulas and Schur Q-Function Identities](https://arxiv.org/abs/1706.01029), Adv. Math. 353, 446–470, Eq. (2.4).

9. A. Bhrushundi (2013), [On testing bent functions](https://eccc.weizmann.ac.il/report/2013/089/), ECCC Report 89, §1.3, Theorem 1.
10. M.-F. Balcan, Y. Li, D. P. Woodruff, H. Zhang (2019), [Testing Matrix Rank, Optimally](https://hongyanz.github.io/publications/SODA_Testing.pdf), SODA, abstract and introduction.

**Provenance.** Generative AI contributed to mathematical exploration, proof construction, formal sources, computations, writing, and separate AI-assisted review. Tae Coshida initiated and coordinated the experiment and selected the publication route; this attribution is not a claim of independent human derivation or verification. Human specialist review and confirmation of priority remain pending. Corrections and literature pointers are welcome through the existing project's GitHub Issues. This note is not submitted to a journal or preprint archive.

**License.** This companion note is made available under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/), to the extent that applicable rights exist and can be granted. Third-party materials retain their own terms. Attribute the Mathematical Theory Genesis project, coordinated by Tae Coshida, and preserve the AI-use disclosure when reasonably practicable.
