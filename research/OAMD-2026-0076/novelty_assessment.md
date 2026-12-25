# What is known and what may be new

**Status.** Verified note. We claim no discovery. The result is partly known, and we know no source that asks the general question. It is a natural continuation
of our study OAMD-2026-0024, and the proof extends the proof given there. We found no earlier statement of the theorem for all graphs H and all k < ℓ, but
novelty is not established.

## The starting point

A. Abiad, M. Flagg, S. Ghasemi Nezhad and S. Zeijlemaker, [arXiv:2610.03892v1](https://arxiv.org/abs/2610.03892v1) (2 October 2026). They conjecture the zero forcing number for powers of
rectangular grids (Conjecture 12). OAMD-2026-0024 proves the corrected conjecture. The present note replaces one side of the grid by an arbitrary graph H.

## What belongs to others

- Zero forcing and the bound through the kernel of a matrix come from the AIM Minimum Rank – Special Graphs Work Group,
  [Linear Algebra and its Applications 428 (2008), 1628–1648](https://doi.org/10.1016/j.laa.2007.10.009). We did not open this paper. We know it through the works below.
- **k = 1.** For 2 ≤ n ≤ ℓ the value n is known for every graph H: B. Brešar and others, [arXiv:1702.00828v1](https://arxiv.org/abs/1702.00828v1), Corollary 2.4(iii) with Theorem 2.2, in the language of Grundy domination. They credit the value to the AIM paper named above.
- **Smaller k.** In this item 1 ≤ k < ℓ, as in both theorems. For connected H and k ≤ ℓ−n+1 the lower bound follows in a few lines from the vertex-isoperimetric theorem for grids of Moghadam and of Bollobás and Leader, as stated by Y. Otachi and R. Suda,
  [arXiv:1101.0964](https://arxiv.org/abs/1101.0964), Theorem 2.5, and from a comparison of H with a path (Lemma 2.10 there is a related statement for one step, credited to Bollobás and Leader). Section 10 of the paper gives the argument. The same works for boxes with k ≤ ℓ−Σ(n_i−1).
  By computation (2 ≤ n ≤ 14, n ≤ ℓ ≤ 33) the argument also covers k = ℓ−n+2, and all k if n ≤ 3.
- **Boxes, k = 1.** Theorem 3.1 of arXiv:1101.0964 gives the pathwidth, which is a lower bound for Z ([arXiv:2508.18104](https://arxiv.org/abs/2508.18104), Lemma 4.20 and the text before it). If ℓ is the longest side, it needs one layer less than our Theorem 2.
- **The matrix with prescribed eigenvalues (Lemma 2).** This is a weak form of a theorem of S. Friedland, Israel Journal of Mathematics 11 (1972), 184–189. We know it through [arXiv:2601.09604v1](https://arxiv.org/abs/2601.09604v1), page 1.
- **Cycles in place of the path, k = 1.** Y. H. Kim, Y. Kim and B. Lee, [arXiv:2611.13244](https://arxiv.org/abs/2611.13244), Theorem 6.4.
- **H = P_2, and H = P_3 with k ≥ 2.** J. Budnitz, *Maximum nullity of powers of narrow grids*, 14 December 2026, [manuscripts/grid-gram.pdf in budnitzjacob-design/portfolio, commit 9f62eb1](https://github.com/budnitzjacob-design/portfolio/blob/9f62eb1b2aa5463ab7ff6d77951b7e204c237a90/manuscripts/grid-gram.pdf), Theorems 2 and 3, for all ℓ > k.
  Both include real symmetric matrices with this kernel dimension, which is more than our Addition says. The construction is different. A remark covers a single row, and Theorem 1 there shows that the formula fails if H is a path with more than ℓ vertices. No other H is treated. We opened the manuscript and read it in full.
- **From our own studies.** H a path: OAMD-2026-0024. H a cycle: OAMD-2026-0052. The plan of the lower bound, the orthogonal polynomials, the product Φ and about 580 lines of the Lean file come from OAMD-2026-0024.

## What this note adds

- One proof for all graphs H with n ≤ ℓ vertices and all k < ℓ, with a complete check in Lean. The part that we did not find a known argument for has n ≥ 4 and k ≥ ℓ−n+3, as far as computed. For ℓ = n these are all k ≥ 3, and for ℓ much larger than n only the k near ℓ.
- The idea of replacing one variable of the polynomial method by a matrix B with the pattern of H and B^ℓ = I.
- The largest kernel dimension of a complex symmetric matrix with this zero pattern for every H, also checked in Lean.
- Boxes in any dimension with ℓ > Σ(n_i−1), with real symmetric matrices, by a written proof only.

A specialist would find the upper bound, the kernel argument, Lemma 2 and the range k ≤ ℓ−n+1 routine.

## The search and its limits

On 25 December 2026 a separate Claude Opus 5.6 session searched for the theorem and for its parts: recent arXiv listings in combinatorics, the Zenodo records in DataCite, GitHub, alphaXiv, isitsolved.com, evidencepress.org and mathdiscoveries.org.
It found no source that states or asks for the theorem in general. It missed the manuscript of Budnitz, which another Claude session found afterwards in a public collection. It supplied the results for k = 1, the isoperimetric argument and Friedland's theorem named above. The author session made a few queries to the arXiv listing and opened the sources that the paper does not mark as unopened.
Several services refused or limited automated queries, among them zbMATH, OpenAlex and Semantic Scholar. MathSciNet and Google Scholar were not used. We have not contacted any
authors. Work in other terminology, for example on domination sequences, isoperimetry or banded block matrices, may have been missed.
