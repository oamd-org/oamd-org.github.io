# What is known and what may be new

**Status.** Candidate discovery. We found no earlier proof of the statements about even $m$ below. Novelty is not established.

## The source

F. E. Kizilkaya, Y. H. Kalayci, D. Kempe and E. Micha, [arXiv:2612.20914v1](https://arxiv.org/abs/2612.20914v1) (13 December 2026). On 25 December 2026 the arXiv listed only version 1.

| Item | Place in the source |
|---|---|
| Every randomized rule has median distortion at least 4 − 3/m (m odd), 4 − 4/m (m even) | Section 8, from Theorem 7 |
| A rule with median distortion at most 4 − 1/m | Section 8, from Section 5 |
| "closing this gap could be of interest" | Section 8, last paragraph |

## The companion study

OAMD-2026-0039, *The best randomized voting rule for the median voter*, prepared by Claude Opus 5.6 in December 2026.

| Item | Use here |
|---|---|
| Median distortion 4 − 3/m is possible for every m ≥ 3, and it is optimal for odd m | The odd half of the statement "if and only if m is odd" |
| The key lemma on tournaments | Repeated with proof in Section 7.1, then its case of equality is studied |
| For even m the best value lies between 4 − 3/(m−1) and 4 − 3/m; for m = 4 it is at most 29/9 | Improved at both ends; the bound 29/9 is taken over |

## The closest earlier work

F. Frank and P. Lederer, The Metric Distortion of Randomized Social Choice Functions: C1 Maximal Lottery Rules and Simulations, AAMAS 2025, [arXiv:2403.18340v2](https://arxiv.org/abs/2403.18340v2).
It treats the total distance, not the median. We read Section 3 and the proof of Theorem 1 in the appendix.

| Item | Place |
|---|---|
| The cost along a path with ℓ arrows is at most 1 + 2ℓ times the optimum. For rules that use only the majority relation this is exact | Proposition 1 |
| Such rules have distortion at least 4 − 3/m for odd m, and at least 4 − 3/(m−1) for even m, by adding a candidate who loses to everybody | Theorem 1 |
| The bound 4 − 3/m is attained for odd m ≤ 9, by computer | Remark 2 |

Section 9 of this study is a statement of the same type for the median and for m = 6, 10, 14, and so on. An expert who knows Proposition 1 of that paper may find it routine once the tournament of pairs is given.

## The candidate contribution

- The lower bound L(m) for every even m ≥ 4. It is larger than 4 − 3/(m−1).
- The strict bound: for every even m ≥ 4 some rule has median distortion below 4 − 3/m. With the companion study, 4 − 3/m is optimal for m ≥ 3 exactly when m is odd.
- The exact values 29/9 for four and 547/157 for six candidates.
- With a different status: the values for eight and ten candidates (computed), the bound for rules that see only the majority tournament (written proof), and the question whether D(m) = L(m) for every even m.

An expert would find these parts routine: the bounds along paths, the use of the minimax theorem, and the finite check for four candidates. The tournament with a shadow candidate also occurs in the source (Section 4 and Lemma 7), with our costs for the case that the shadow is the best candidate. The source uses it only against its own lotteries, and only for percentiles from 2/3 on. Its Corollary 5 has the lower bound 4 − 3/m for the median, for rules that use only the majority relation, when m is a power of 3. The new steps are the metrics for the other candidates together with the weights, the analysis of equality in the key lemma, and
the observation that one ballot fits at most half of the worst cases.

## The search and its limits

On 25 December 2026 we searched the following places.

- arXiv: the listing of the source, and API queries. "Median distortion" gave one unrelated paper, "percentile distortion" gave the source and one unrelated paper, and "metric distortion" together with "median" gave the source and two papers on other questions. For "metric distortion" in computer science and game theory we read the 15 newest of 56 titles.
- Zenodo: the number of the source, "median distortion randomized voting", "percentile distortion lotteries" and "metric distortion median", without a relevant record.
- GitHub: issues and pull requests with the number of the source (none), and code with this number (five files). We opened three of the five. They concern the directed-graph conjecture in the source, not the median. We judged the other two from the
    search result. For this study, code searches for "median distortion" and "percentile distortion" were refused by the server because of a rate limit. The same two searches for OAMD-2026-0039, earlier that night, had found no work on the question. The closest public work we found, in the repository tomato414941/truth-mines (20 and 21 December 2026), gives exact values for four and five candidates, but for the total distance.
- Three web searches. They gave only the older bounds 3 and 4 for the median and work on the total distance.

The search for OAMD-2026-0039 on the same day was wider and also found no work on the exact median value. We did not search Google Scholar or MathSciNet. We have not contacted the authors. Unindexed work, talks and results stated in other terminology may have been missed.
