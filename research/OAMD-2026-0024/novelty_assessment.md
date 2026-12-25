# What is known and what may be new

**Status.** Candidate discovery, for grids with b ≥ 4 rows and ℓ ≥ b columns and the b−3 largest values of k, that is ℓ−b+3 ≤ k < ℓ. For these we found no earlier proof of the corrected conjecture and no known theorem that gives it.
For 2 ≤ k ≤ ℓ−b+2 the formula follows from known theorems (first known route below), although we found no place that says so. For b ≤ 3 it was known, the main part by J. Budnitz (see below). For k = 1 it was known for all grids. Novelty is not established.

## The source

A. Abiad, M. Flagg, S. Ghasemi Nezhad and S. Zeijlemaker, [arXiv:2610.03892v1](https://arxiv.org/abs/2610.03892v1) (2 October 2026), the only version
listed on 25 December 2026. An [SSRN record](https://doi.org/10.2139/ssrn.7380668) of the same paper was created on 31 August 2026. We could not open its text.

| Item in the source | Content |
|---|---|
| Propositions 7 and 8 | Z and the largest kernel dimension for powers of paths and cycles. The source says that they can be read off from earlier work on the minimum rank. The path case is our case b = 1 |
| Proposition 11 | Upper bound Z ≤ bk for ℓ ≥ k+1 |
| Text after Proposition 11 | Computation for b ≤ 3, k ≤ 3, ℓ ≤ 10, and the known value min{b, ℓ} for k = 1 |
| Conjecture 12 | Z = bk for all b ≥ 1, k ≥ 1, ℓ ≥ k+1 |

## What belongs to others

- The question, the conjecture and the upper bound in Theorem 1 belong to the source.
- Zero forcing and the bound through the kernel of a matrix come from the AIM Minimum Rank – Special Graphs Work Group,
  [Linear Algebra and its Applications 428 (2008), 1628–1648](https://doi.org/10.1016/j.laa.2007.10.009). We know this paper through the source.
- The failure of the printed formula for b = 3, ℓ = 2, k = 1 was recorded by the GitHub project trureturing on 13 October 2026
  ([issue 16240](https://github.com/the-omega-institute/trureturing/issues/16240)) and checked in Lean
  ([pull request 16279](https://github.com/the-omega-institute/trureturing/pull/16279), merged on 14 October 2026). Both pages say that the corrected
  version for b ≤ ℓ is unresolved.
- The project Lean4Human lists the printed conjecture as disproved
  ([page](https://github.com/lean4human/L4H-20261209-003359-DA54-AbiadFlaggGhasemiNezhadZeijlemakerGridPowerZeroForcing), December 2026).
- The trureturing project proved the source's Conjecture 10 on spiders ([pull request 16437](https://github.com/the-omega-institute/trureturing/pull/16437), and
  [24526](https://github.com/the-omega-institute/trureturing/pull/24526) for legs of different lengths). We do not claim it.
- J. Budnitz, [Maximum nullity of powers of narrow grids](https://github.com/budnitzjacob-design/portfolio/blob/9f62eb1b2aa5463ab7ff6d77951b7e204c237a90/manuscripts/grid-gram.pdf), a manuscript of 14 December 2026 on GitHub,
  proves the corrected formula and the largest kernel dimension for two rows (Theorem 2) and for three rows with k ≥ 2 (Theorem 3). The matrices there are different from ours. Theorem 1 there shows that the printed
  conjecture fails whenever b > ℓ ≥ k+1. This was before our first version. We learned of it after publishing version 3.
- **The polynomial method.** Section 4 of the source applies a polynomial of degree k to a matrix of the base graph in order to bound Z of the k-th power (Theorem 20).
- **First known route to a part of the lower bound.** Z is at least the pathwidth ([arXiv:2508.18104](https://arxiv.org/abs/2508.18104), Lemma 4.20 and the text before it, credited
  there to Aazami and to Barioli et al.). The pathwidth is bounded below by the vertex-isoperimetric function, which is known for grids
  ([arXiv:1101.0964](https://arxiv.org/abs/1101.0964), Theorems 2.2 and 2.5, the latter credited to Moghadam and to Bollobás and Leader). For b ≤ ℓ and
  k < ℓ the resulting bound equals bk exactly when k ≤ ℓ−b+2. Section 10 of the paper gives the short argument. So this part of Theorem 1 is a consequence of known theorems.
- **Second known route.** Theorem 20 and Remark 21 of the source, applied to a weighted grid, appear to give the bound for k ≤ ℓ−b+1. This was checked for b ≤ 5 and ℓ ≤ 7 and is not proved.

We found no place that states either consequence for grid powers.

## The candidate contribution

- A proof of the corrected Conjecture 12, Z = bk for all b ≤ ℓ and 1 ≤ k < ℓ. Of these, the cases with b ≤ 3 or k = 1 were known, and the cases with k ≤ ℓ−b+2 follow from known theorems. The cases that do not follow from known theorems, as far as we found, are those with b ≥ 4 and k ≥ ℓ−b+3. The smallest is b = ℓ = 4, k = 3.
- The value of Z for the larger powers, max(b, ℓ) − 1 ≤ k ≤ b + ℓ − 2. The source does not ask for it. The first route gives part of these cases too.
- The matching largest kernel dimension and smallest rank of real symmetric matrices (written proof only). For b = 1 and k ≤ ℓ − 2 this is Proposition 7 of the source. For b = 1 and k = ℓ − 1 the power is a complete graph and the case is immediate. For k ≤ ℓ − 1 with b = 2, or with b = 3 and k ≥ 2, it is due to Budnitz.

A specialist would find the upper bounds, the kernel argument and the two known routes routine. The construction of the matrix in full generality is the part that may be new.

## The search and its limits

On 25 December 2026 we searched the web, arXiv, GitHub and Zenodo for the source, its conjecture numbers, and zero forcing, minimum rank, maximum nullity and pathwidth of powers
of grids. Among the 29 arXiv papers since 15 September 2026 with "zero forcing" in the abstract we searched the full texts of 15. None cites the source or mentions
grid powers. Semantic Scholar and Crossref listed no citation of the source. We did not use MathSciNet or Google Scholar, and zbMATH gave no usable answer. We have not
contacted the authors. Unindexed work and results in other terminology may have been missed. This search did miss the manuscript of J. Budnitz. A later search of public GitHub collections found it.
