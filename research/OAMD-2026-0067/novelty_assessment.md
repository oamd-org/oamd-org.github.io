# What is known and what may be new

**Status.** Note, partly known. The matrix bounds behind Theorems 2 and 3 were published before us. We found no earlier proof of the three theorems as statements about phase retrieval. Novelty is not established.

## The source

Z. Xu, Z. Xu and X. Zhang, [arXiv:2510.04099v3](https://arxiv.org/abs/2510.04099v3) (14 February 2026), state the conjecture on page 4 as Conjecture 1.2. On 25 December 2026 this was the latest version. We read the definitions, the statements, and the proofs of Lemma 2.3 and Theorem 1.2(i).

## What belongs to others

- The question of the best measurement matrix for given m and d: Y. Xia, Z. Xu and Z. Xu, [Mathematics of Computation 94 (2025)](https://doi.org/10.1090/mcom/4042), Question II. They also found the smallest condition number in the plane for odd m.
- The conjecture, and its proof in the plane when m is not a power of two: the source, Theorem 1.2. For those m the source also describes all optimal frames.
- That some optimal frame is always tight: the source, Lemma 2.3.
- The example of a tight optimal frame of four vectors in the plane: the source, Remarks 1.1 and 3.2.
- The formula for the lower Lipschitz constant: R. Balan and Y. Wang, [arXiv:1308.4718](https://arxiv.org/abs/1308.4718), Theorem 4.3 of the journal version.
- The planar inequality in the proof of Theorem 3, with its case of equality: J. Acevedo, G. Blekherman, S. Debus, S. Lee and C. Riener, [arXiv:2608.15444](https://arxiv.org/abs/2608.15444), Theorem 3.16 of version 1 (15 August 2026), Lemma 3.3 and Corollary 4.16 of version 3. The inequality is also Theorem 1 of M. J. Colbrook, [manuscript of 11 September 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/main/references/colbrook-frames-2026-09-11/manuscripts/planar_projection_bound.pdf). We found both after we had proved it.
- The bound on λ for six vectors and its case of equality, for all projections of rank 3: the same five authors, [arXiv:2612.26932](https://arxiv.org/abs/2612.26932) (16 December 2026), Proposition 2.2 and Theorem 2.3. Table 1 there also has the value for five vectors.
- The value (5+√5)/2 for tight frames of five vectors of equal length, as a worst-case condition number after two lost coefficients: J. Rodini Filho, [preprint of 29 September 2026](https://doi.org/10.5281/zenodo.23040328), Corollary 3.
- The bound for tight frames of six vectors of equal length: R. Holmes and V. Paulsen (2004), as quoted by B. Bodmann and V. Paulsen, [arXiv:math/0406134](https://arxiv.org/abs/math/0406134), page 6. We have not read the paper of 2004.
- The counting argument for six vectors is a variant of the Welch bound. That the icosahedron gives six equiangular lines is classical.

## The candidate contribution

- In the plane every optimal frame is tight, for every m ≥ 3. Only the powers of two are new. The proof does not depend on the parity of m.
- For six vectors in space: the step from projections to the condition number of any frame, the check that the icosahedral frame attains the bound in every splitting, and the tightness of all optimal frames. The bound for projections was known.
- For five vectors in space: the step to all frames and the tightness of all optimal frames. The bound for projections and its case of equality were known.

The proofs are short. The conjecture is settled only in part: it stays open in space for m ≥ 7 and in every dimension d ≥ 4.

## The search and its limits

On 25 December 2026 an AI system searched

- DataCite and Zenodo for the number of the source and for combinations of "phase retrieval" with "optimal frames", "condition number", "harmonic frame", "icosahedron" and "equiangular tight frame";
- GitHub (code, issues, repositories) for the numbers of the two main papers, and the file names in six public collections of AI-generated mathematics. GitHub returned incomplete lists for three of them;
- the site isitsolved.com for both numbers and for "phase retrieval", "tight frame" and "condition number";
- the alphaXiv page of the source, where we saw no discussion;
- OpenAlex, which listed no work citing the source.

None of these showed an answer to the conjecture or an optimal frame in dimension three. A second AI session searched again on the same day, with arXiv, zbMATH, Crossref, Semantic Scholar, Zenodo, GitHub and five web searches. It found the papers on locally positive semidefinite matrices and on lost coefficients named above, which treat the same extremal problems in other words. It found no proof of the conjecture for powers of two. Neither session searched MathSciNet or Google Scholar or read the journal version of the source, and we have not contacted the authors. More results in other terminology may have been missed.
